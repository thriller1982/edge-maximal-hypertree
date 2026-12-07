"""Compare independently derived ordered role overlaps against Lean's data."""
from ast import literal_eval
from collections import Counter, deque
from pathlib import Path
import re
from port_automaton import states, nexts, endpoints

def read_array(src,name):
    return literal_eval(re.search(rf"def {name} .*? := #\[(.*?)\]", src, re.S)[1])

def read_table():
    txt=(Path(__file__).resolve().parents[1]/'Lean'/'PortRolesData.lean').read_text()
    m=re.search(r'def next .*? := #(\[.*?\n\])',txt,re.S)
    return literal_eval(m[1]),read_array(txt,'ranks')

def differences(binary, symbolic):
    return {(i,j) for i,row in enumerate(symbolic) for j in row if j not in binary[i]} | {
        (i,j) for i,row in enumerate(binary) for j in row if j not in symbolic[i]}

def main():
    table,ranks=read_table()
    pos={k:i for i,k in enumerate(states)}
    expected=[[pos[q] for q in row] for row in nexts().values()]
    assert len(table)==len(ranks)==96 and not differences(table,expected), 'Lean table mismatch'
    assert sum(map(len,table))==104
    assert all(ranks[i]>ranks[j] for i,row in enumerate(table) for j in row)
    # Independent bottom-up path count by dynamic programming on ranks;
    # record ordered endpoint roles of the paths rather than DFS trails.
    end=Counter()
    for root in range(len(states)):
        Q=Counter({(root,1):1})
        for i in sorted(range(len(states)),key=ranks.__getitem__,reverse=True):
            for l in range(1,13):
                p=Q[i,l]
                if not p: continue
                if l>=3:
                    a,b=endpoints([states[root],states[i]])
                    if a==b: end[a,l]+=p
                for j in table[i]:
                    Q[j,l+1]+=p
    assert sum(end.values())==8 and {i for _,i in end}=={3,5}
    broken=[list(row) for row in table]
    for i,row in enumerate(broken):
        if row:
            e=row.pop()
            assert differences(broken,expected)=={(i,e)}
            break
    print('role certificate: 96 states, 104 transitions, 8 geometric returns; deletion control passed')

if __name__=='__main__':
    main()
