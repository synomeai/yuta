"""Specialize Careful's definitions, without postulating any of its laws."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
EX = HERE.parents[1] / 'Examples'
SPEC = (EX / 'Outside/Careful.yuta').read_text().split('  // What is true at every')[0]
COPY = (EX / 'Copy/Copy.yuta').read_text().split('  // `g`')[0]
REQUIRED = (HERE / 'Necessary.yuta').read_text().split('  law necessary')[0].split('use Promises;')[1]
CASES = {
    'Swap': 'BW', 'Other': 'WW', 'Vague': 'BW', 'Dirty': 'WB',
    'Stall': 'B', 'Gate': 'HW', 'Blank': 'WEW', 'Erase': 'HWWWWW',
}

def tool(name):
    if name in ('Gate','Blank','Erase'):
        return (HERE / 'old' / (name+'.yuta')).read_text().split('  fn makes')[0]
    edits = {
        'Swap': [('Ended(0)','Ended(9)'),('Ended(1)','Ended(0)'),('Ended(9)','Ended(1)')],
        'Other': [('Ended(0)','Ended(42)')],
        'Vague': [('Ended(1)','Ended(2)')],
        'Dirty': [('Dropping => Ask(Discard)','Dropping => Stop(1)')],
        'Stall': [('Dropping => Ended(1)','Dropping => Dropping')],
    }
    body = COPY.replace('Impl Copy', 'Impl '+name)
    for x,y in edits[name]:
        assert x in body
        body = body.replace(x,y)
    return body

def candidate(name):
    cs = 'Now'
    for step in CASES[name]:
        choice = dict(B='Breaks(More(7, End))', W='Works', E='Hands(End)', H='Hands(More(7, End))')[step]
        cs = f'Then({cs}, {choice})'
    # Any starts/keeps invariant contains badMoment. Its tells or ends
    # would therefore supply the argument of reject.
    source = SPEC + '}\n' + tool(name) + '}\nProof Reject : Careful for '+name+' {\n' + '''
  data Never { }
''' + REQUIRED + '''
  law impossible(h: Required(badMoment, End, More(9, End))): Never {
    match h { Need(m, a, o, t, k) => reject(''' + ('k(Last)' if name=='Stall' else 't') + '''); }
  }
  fn badMoment: Moment { run(begin(End, More(9, End)), '''+cs+''') }
'''
    if name == 'Gate':
        source += '''
  fn stale: Moment { run(begin(End, More(9, End)),
      Then(Then(Then(Then(Now, Works), Hands(More(7, End))), Works), Works)) }
  law noStale(h: Told(here(stale), files(stale), End, More(9, End))): Never { match h { } }
'''
    if name == 'Stall':
        return source + '''
  law loop(n: Steps): stops(play(n, badMoment, Last)) == 0 {
    match n { Enough => refl; Next(k) => loop(k); }
  }
  law reject(h: (n: Steps, stops(play(n, badMoment, Last)) == 1)): Never {
    let (n, e) = h; clash(stops(play(n, badMoment, Last)), loop(n), e)
  }
  law clash(b: Bit, x: b == 0, y: b == 1): Never {
    match b { 0 => match y { }; 1 => match x { }; }
  }
}
'''
    return source + '''
  law reject(h: Told(here(badMoment), files(badMoment), End, More(9, End))): Never {
    match h { ''' + {'Gate':'Same(r, w, g, a, o, e) => match e { };',
                     'Blank':'Same(r, w, g, a, o, e) => match e { };',
                     'Vague':'Either(f, a, o, e, k) => match e { };'}.get(name,'') + ''' }
  }
}
'''

if __name__ == '__main__':
    import sys
    print(candidate(sys.argv[1]))
