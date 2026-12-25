"""B4.4a-f research model. A receiver supplies ordered rules and their inputs.
The caller owns the immutable values and the old, checked snapshot.
"""
from dataclasses import dataclass
from typing import Callable


@dataclass(frozen=True)
class Result:
    tag: str
    value: object = None


@dataclass(frozen=True)
class Rule:
    name: str
    inputs: tuple[str, ...]
    evaluate: Callable[..., Result]


@dataclass(frozen=True)
class Snapshot:
    rules: tuple
    records: tuple


def verify(rules, choices, prior=None):
    # Rule implementations, checker version and ambient basis are fixed for
    # the life of this graph. Changing the graph forces a fresh evaluation.
    rules = tuple(rules)
    if prior is not None and prior.rules != rules:
        prior = None
    outputs = {k: Result("provided",v) for k,v in choices.items()}
    records, hits = [], []
    seen = set()
    names = {r.name for r in rules}
    if len(names)!=len(rules) or names.intersection(choices):
        raise ValueError("duplicate node or shadowed rule")
    for i,rule in enumerate(rules):
        if names.intersection(rule.inputs) - seen:
            raise ValueError("forward or cyclic dependency")
        seen.add(rule.name)
        args = tuple(outputs.get(k,Result("missing",k)) for k in rule.inputs)
        if prior is not None and prior.records[i][0]==args:
            answer=prior.records[i][1]
            hits.append(rule.name)
        else:
            blockers=tuple(k for k,a in zip(rule.inputs,args)
                           if a.tag not in ("provided","ok"))
            answer=(Result("waiting",blockers) if blockers else
                    rule.evaluate(*(a.value for a in args)))
        outputs[rule.name]=answer
        records.append((args,answer))
    return outputs,Snapshot(rules,tuple(records)),tuple(hits)
