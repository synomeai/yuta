"""Application check. Strip empty rows and replace explicit data discards.
Only fixture preparation sees the removed source, not either generator."""
import re
from lab3 import *
from consume3 import discard, focus
from clash3 import reduced, complete
def read(name): return (ALLOC/(name+'.yuta')).read_text()
def main():
    spec=read('Spec')
    def lower(s,ty,want):
        # The expected type and the resolved defining module are inputs here.
        simple,n=re.subn(r'match (close\([^{};]*\)) \{ Done => ([^;]*); \}',r'let _ = \1; \2',s)
        assert n==want
        def emit(m):
            return '{ '+discard(spec,m[1],'Unit',m[2],ty)+' }'
        text,count=re.subn(r'let _ = (close\([^{};]*\)); ([^;{}]*)\s*(?=[;}])',emit,simple)
        assert count==n
        return text
    laws=lower(complete(reduced(read('Laws'))[0]),'N',1)
    client=lower(read('Client'),'Answer',2)
    def simplify(text,neutral):
        # A single, typed neutral exposed by the preceding rewrites is input.
        text,n=re.subn(r'  law (?:unit|ended)\(.*\n','',text)
        assert n==1
        text,n=re.subn(r'rewrite (?:unit|ended)\(close\(.*; refl', 'refl', text)
        assert n==1
        pos=text.index('refl',text.index('law decode(' if 'law decode(' in text else 'law observed('))
        return text[:pos]+focus(spec,'Unit',neutral)+text[pos+4:]
    laws=simplify(laws,'close(free(u,a,n,q))')
    client=simplify(client,'close(free(work(p,s),a,n,q))')
    trace=lower((CASES.parent/'Trace.yuta').read_text(),'TraceResult',1)
    for name,result in [('FirstFit','Seen(0, 7)'),('Last','Seen(3, 7)')]:
        impl=read(name)
        if name=='FirstFit':impl=complete(reduced(impl)[0])
        check('demo '+name,[spec,laws,client,impl],args=['demo','4','Then(Scope(1,Scope(0,Stop)),Scope(3,Stop))','7'],value=result,sec=90)
        check('fragmented '+name,[spec,impl,trace],args=['fragmented'],value='Merged(1, 9, 5)',sec=90)
if __name__=='__main__':main()
