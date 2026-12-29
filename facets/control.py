"""Exact controls for an intrinsic facet count in dimension two."""
from fractions import Fraction as Q
from itertools import product
import json
def evaluate(h,x):
 a,b,r=h
 return r-a*x[0]-b*x[1]
def checks(h):
 rows=((-1,0,0),(1,0,1),(0,-1,0),(0,1,h))
 vertices=set(product([0,1],[0,h]))
 outside=[(-1,0),(2,0),(0,-1),(0,h+1)]
 assert all(all(evaluate(g,w)>=0 for w in vertices) for g in rows)
 for i,u in enumerate(outside):
  assert all((evaluate(g,u)<0)==(i==j) for j,g in enumerate(rows))
 faces=[frozenset(w for w in vertices if evaluate(g,w)==0) for g in rows]
 proper=set(f for f in faces if f and f!=vertices)
 assert len(proper)==(4 if h else 2)
 strict=[all(evaluate(g,w)>0 for g in rows) for w in [(Q(1,2),Q(h,2))]]
 assert strict[0]==bool(h)
 return dict(rows=len(rows),nonredundant=len(outside),proper_traces=len(proper),
             rows_tight_everywhere=faces.count(vertices),strict_center=strict[0])
a=checks(1)
b=checks(0)
assert a['rows']==a['proper_traces']==4 and b['rows']==4 and b['proper_traces']==2
print(json.dumps(dict(status="PASS",strategy_name="intrinsic_maximal_face_bijection_for_the_same_polyhedron",
 target_axiom="The allowed table affinely spans its ambient space and is contained in the same real polyhedron.",
 dropped_axiom="Keep nonempty bounded input and irredundancy, but replace the square by its base segment in the same plane.",
 fake_world="For the segment, the two opposing vertical bounds are both essential as inequalities but both cut the entire set, not a proper face.",
 true_margin="2",fake_margin="0",fake_world_ruptured=True,
 witness_details={"square":a,"segment":b,"comparison":"The square has four edges. The segment has only two nonempty maximal proper faces, its endpoints."})))
