from run import HERE,ROOT

bits = ["Off","On"]
boxes = [f"Box({x})" for x in bits]
pages = ["Blank","Ink"]
cells = [f"Cell({x})" for x in pages]

def lists(cons,end,values,n):
    rows = [end]
    for _ in range(n):
        rows = [end]+[f"{cons}({v}, {tail})" for v in values for tail in rows]
    return rows

chains = lists("Next","End",boxes,5)
chains.append("Next(Box(Off), "*40+"End"+")"*40)
desk = ROOT/"Examples/Desk.yuta"
count = ROOT/"Examples/Count.yuta"
tapes = ["Mark("*i+"Blank"+")"*i for i in range(12)]
alias = HERE.parent/"LinearMemory/Alias.yuta"
payload = alias.parent/"Indexed/Payload.yuta"
flow = HERE/"Flow.yuta"
trails = ["Step("*i+"Stop"+")"*i for i in (0,1,2,5,31,32,33,48)]
cases = [
    (flow,"Flow.siblings",[bits]),(flow,"Flow.drainCall",[trails]),
    (flow,"Flow.pairCall",[bits,bits]),
    (flow,"Flow.keepOnce",[bits]),(flow,"Flow.keepChild",[bits]),
    (flow,"Flow.second",[bits]),
    (flow,"Flow.choose",[bits,boxes,boxes]),(flow,"Flow.through",[bits]),
    (flow,"Flow.shared",[bits]),(flow,"Flow.nested",[bits]),
    (flow,"Flow.local",[bits]),(flow,"Flow.scratch",[bits]),
    (flow,"Flow.keep",[bits]),(flow,"Flow.pick",[bits]),
    (flow,"Flow.alias",[boxes]),(flow,"Flow.twice",[bits]),
    (flow,"Flow.pipeline",[chains]),(flow,"Flow.duo",[chains]),
    (alias,"Alias.observe",[boxes]),(alias,"Alias.fresh",[bits]),
    (payload,"Payload.inspect",[bits]),
    (desk,"Desk.copy",[cells]),(desk,"Desk.read",[cells]),
    (desk,"Desk.clear",[lists("Full","Empty",cells,5)]),
    (count,"Count.add",[[str(i) for i in range(8)]]*2),
    (count,"Count.close",[tapes]),(count,"Count.turn",[tapes,tapes])]
