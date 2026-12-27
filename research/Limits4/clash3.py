"""Complete uncovered patterns from equality assumptions; MN checks the actual clash."""
import re
from lab3 import *

def close_at(s,i):
    depth=0
    for j in range(i,len(s)):
        if s[j] in '({[': depth+=1
        if s[j] in ')}]':
            depth-=1
            if not depth:return j
    raise ValueError(s[i:i+60])

def parts(params):
    start=depth=0
    for i,c in enumerate(params+','):
        if c in '({[':depth+=1
        if c in ')}]':depth-=1
        if c==',' and not depth:
            yield params[start:i].strip()
            start=i+1

def complete(source):
    # First-order fragment. The caller supplies only the reduced program.
    s=re.sub(r'//[^\n]*','',source)
    edits={}
    for decl in re.finditer(r'\b(?:law|fn)\s+\w+\s*\(',s):
        i=close_at(s,decl.end()-1)
        facts=[]
        for arg in parts(s[decl.end():i]):
            name,_,ty=arg.partition(':')
            if '==' in ty and '->' not in ty and name.strip().isidentifier():
                facts.append((name.strip(),ty))
        if not facts:continue
        start=s.find('{',i)
        if start<0 or ';' in s[i:start]:continue
        end=close_at(s,start)
        for mat in re.finditer(r'\bmatch\s+(\w+)\s*\{',s[start:end]):
            x=mat[1]
            hs=[n for n,ty in facts if re.search(r'\b'+re.escape(x)+r'\b',ty)]
            if len(hs)!=1:continue
            op=start+mat.end()-1
            j=close_at(s,op)
            body=s[op+1:j].rstrip()
            if not body or body.startswith('refl '):continue
            # Failure of this candidate can never establish impossibility.
            edits[j]=('' if body.endswith(';') else ';')+' _ => match '+hs[0]+' { }; '
    for j,t in sorted(edits.items(),reverse=True): s=s[:j]+t+s[j:]
    return s

def reduced(source):
    # Test fixture only. No branch positions or names returned to complete().
    return re.subn(r'\b(?:\w+)(?:\([^;{}=]*\))?\s*=>\s*match (?:ok|e|small)\s*\{\s*\}\s*;', '',source)
def main():
    s=sample('Impossible')
    check('missing',s,False,value='no case for End')
    for tag,src in [('reachable',s.replace('_ => No','_ => Yes')),
                    ('lost Free',s.replace('Free(t) => (t, refl);','End => (End, refl);')),
                    ('no evidence',s.replace('gap(m) == Yes','m == m')),
                    ('bad result',s.replace('(t, refl)','(End, refl)'))]:
        check(tag,complete(src),False)
    check('completed',complete(s))
    check('renaming',complete(s.replace('e: gap','proof: gap')))
    spec=(ALLOC/'Spec.yuta').read_text()
    for name,n in [('Laws',18),('FirstFit',1)]:
        program,count=reduced((ALLOC/(name+'.yuta')).read_text())
        assert count==n,(count,n)
        check(name+' omitted '+str(n),[spec,program],False,sec=90)
        check(name+' completed',[spec,complete(program)],sec=90)
if __name__=='__main__':main()
