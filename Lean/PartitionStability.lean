import LinearMain
import ClippedMain

namespace Hypertree.GraphCount

def partA (L:List Nat) (p:Nat→Bool) := L.filter p
def partB (L:List Nat) (p:Nat→Bool) := L.filter fun x=>!(p x)

def orderedInside (L:List Nat) (g:Nat→Nat→Bool) := tally L (degree L g)
def crossPresent (L:List Nat) (p:Nat→Bool) (g:Nat→Nat→Bool) :=
    tally (partB L p) (degree (partA L p) g)
def crossAbsent (L:List Nat) (p:Nat→Bool) (g:Nat→Nat→Bool) :=
    (partA L p).length*(partB L p).length-crossPresent L p g

def bipartiteDistance (L:List Nat) (p:Nat→Bool) (g:Nat→Nat→Bool) :=
  orderedInside (partA L p) g+orderedInside (partB L p) g+
    2*crossAbsent L p g

def imbalance (L:List Nat) (p:Nat→Bool) :=
  ((partA L p).length-(partB L p).length)+((partB L p).length-(partA L p).length)

theorem parts_imbalance_identity (a b:Nat) :
    (a+b)*(a+b)=4*(a*b)+((a-b)+(b-a))*((a-b)+(b-a)) := by
  rcases Nat.le_total a b with h|h
  · let c:=b-a
    have E:b=a+c := by unfold c; omega
    have N:a-b=0 := by omega
    rw [N,Nat.zero_add,E]
    have T:a+c-a=c := by omega
    rw [T]
    simp only [Nat.mul_add,Nat.add_mul]
    have H:a*c=c*a := Nat.mul_comm ..
    omega
  · let c:=a-b
    have E:a=b+c := by unfold c; omega
    have N:b-a=0 := by omega
    rw [N,Nat.add_zero,E]
    have T:b+c-b=c := by omega
    rw [T]
    simp only [Nat.mul_add,Nat.add_mul]
    have H:b*c=c*b := Nat.mul_comm ..
    omega

theorem adj_degree_split (L:List Nat) (p:Nat→Bool) (g:Nat→Nat→Bool) (x:Nat) :
    degree L g x=degree (partA L p) g x+degree (partB L p) g x := by
  rw [degree_tally,degree_tally,degree_tally]
  exact tally_partition L _ p

theorem neighbor_indegree_max_one {L:List Nat} {g:Nat→Nat→Bool}
    (nd:L.Nodup) (one:OneCommon L g) {v u:Nat} (hv:v∈L) (hu:u∈partA L (g v)) :
    degree (partA L (g v)) g u≤1 := by
  have UV := List.mem_filter.mp hu
  apply unique_filter_bound _ _ (nd.filter _)
  intro x hx y hy h1 h2
  have XX := List.mem_filter.mp hx
  have YY := List.mem_filter.mp hy
  exact one v hv u UV.1 UV.2 x XX.1 y YY.1 XX.2 h1 YY.2 h2

/-- Stability for near-extremal graphs in which every edge is in at most
    one triangle. Distances use ordered pairs. -/
theorem oneCommon_stability {L:List Nat} {g:Nat→Nat→Bool} {D:Nat}
    (nd:L.Nodup) (sym:∀ a b,g a b=g b a) (one:OneCommon L g)
    (E:L.length*L.length≤2*orderedInside L g+D) :
    ∃ p:Nat→Bool,
      imbalance L p*imbalance L p≤D+2*L.length ∧
      2*crossAbsent L p g≤D+2*L.length ∧
      2*bipartiteDistance L p g≤3*D+8*L.length := by
  by_cases no:L=[]
  · subst L
    exact ⟨fun _=>false,by simp [imbalance,partA,partB],by simp [crossAbsent,crossPresent,partA,partB,tally],
      by simp [bipartiteDistance,crossAbsent,crossPresent,orderedInside,partA,partB,tally]⟩
  obtain ⟨v,hv,vm⟩:=exists_max_degree g L no
  let p:=g v
  let A:=partA L p
  let B:=partB L p
  let a:=A.length
  let b:=B.length
  let n:=L.length
  let eA:=orderedInside A g
  let eB:=orderedInside B g
  let c:=crossPresent L p g
  let d:=crossAbsent L p g
  let sep:=imbalance L p
  have eq:n=a+b := length_partition L p
  have D0:a=degree L g v := rfl
  have tA:eA≤a := by
    have M:=tally_bound A (degree A g) 1 (fun u hu=>neighbor_indegree_max_one nd one hv hu)
    simpa [eA,orderedInside,a] using M
  have V:=tally_bound B (degree L g) a (by
    intro u hu
    rw [D0]
    exact vm u (List.mem_filter.mp hu).1)
  have V0:=tally_ext B (degree L g) _ (fun u _=>adj_degree_split L p g u)
  rw [tally_add] at V0
  change tally B (degree L g)=c+eB at V0
  change tally B (degree L g)≤b*a at V
  rw [V0,Nat.mul_comm] at V
  have DE:a*b=c+d := by
    have e:d=a*b-c := rfl
    omega
  have tB:eB≤d := by omega
  have tT:=partition_degrees L g p sym
  change orderedInside L g=eA+eB+2*c at tT
  have bal:n*n=4*(a*b)+sep*sep := by
    rw [eq]
    exact parts_imbalance_identity a b
  have ndist:bipartiteDistance L p g=eA+eB+2*d := rfl
  refine ⟨p,?_,?_,?_⟩
  · change sep*sep≤D+2*n
    change n*n≤2*orderedInside L g+D at E
    rw [bal,tT] at E
    omega
  · change 2*d≤D+2*n
    change n*n≤2*orderedInside L g+D at E
    rw [bal,tT] at E
    omega
  · rw [ndist]
    change 2*(eA+eB+2*d)≤3*D+8*n
    change n*n≤2*orderedInside L g+D at E
    rw [bal,tT] at E
    omega

end Hypertree.GraphCount

namespace Hypertree
open GraphCount

theorem shadowCompl_oneCommon {H:List Triple} {n:Nat} (h:SemicycleSaturated n H) :
    OneCommon (List.range n) (shadowCompl H) := by
  intro u hu v hv huv x hx y hy hux hvx huy hvy
  have ⟨h1,h2⟩ := (compl_iff H u v).1 huv
  have ⟨h3,h4⟩ := (compl_iff H u x).1 hux
  have ⟨h5,h6⟩ := (compl_iff H v x).1 hvx
  have ⟨h7,h8⟩ := (compl_iff H u y).1 huy
  have ⟨h9,h10⟩ := (compl_iff H v y).1 hvy
  exact shadow_complement_unique_triangle h (List.mem_range.mp hu) (List.mem_range.mp hv)
    (List.mem_range.mp hx) (List.mem_range.mp hy) ⟨⟨h1,h3,h5⟩,h2,h4,h6⟩ ⟨⟨h1,h7,h9⟩,h2,h8,h10⟩

theorem shadow_gap_budget {n:Nat} {H:List Triple} (h:SemicycleSaturated n H)
    (hn:4≤n) :
    3*(n*n-2*orderedInside (List.range n) (shadowCompl H))≤40*H.length+15*n-5*(n*n) := by
  let L:=List.range n
  let g:=degree L (shadowCompl H)
  let f:=degree L (nonisoBool H)
  have hh : tally L (fun x=>g x+f x+1)=tally L (fun _=>n) :=
    tally_ext L _ _ (by intro x hx; simpa [L,g,f] using row_partition H L (List.nodup_range n) x hx)
  rw [tally_add,tally_add,tally_const,tally_const] at hh
  simp only [L,List.length_range,Nat.mul_one] at hh
  change tally L g+tally L f+n=n*n at hh
  have UB:=shadowCompl_exact h hn
  have Hs := saturated_shadow_tradeoff_9 h
  change 6*tally L f+2*(n*n)≤40*H.length+9*n at Hs
  change 3*(n*n-2*tally L g)≤40*H.length+15*n-5*(n*n)
  change 2*tally L g≤n*n at UB
  omega

/-- At near-minimal size the complement of the non-isolated shadow is
    close to a balanced complete bipartite graph. -/
theorem saturated_shadow_stability {n:Nat} {H:List Triple}
    (h:SemicycleSaturated n H) (hn:4≤n) :
    ∃ p:Nat→Bool,
      let E:=40*H.length+15*n-5*(n*n)
      let L:=List.range n
      3*(imbalance L p*imbalance L p)≤E+6*n ∧
      6*crossAbsent L p (shadowCompl H)≤E+6*n ∧
      6*bipartiteDistance L p (shadowCompl H)≤3*E+24*n := by
  let L:=List.range n
  let D:=n*n-2*orderedInside L (shadowCompl H)
  have H0 : L.length*L.length≤2*orderedInside L (shadowCompl H)+D := by
    change (List.range n).length*(List.range n).length≤_
    rw [List.length_range]
    unfold D
    omega
  obtain ⟨p,A,B,C⟩:=oneCommon_stability (List.nodup_range n) (shadowCompl_symm H) (shadowCompl_oneCommon h) H0
  have H1:=shadow_gap_budget h hn
  change 3*D≤_ at H1
  simp only [List.length_range] at A B C
  exact ⟨p,by omega,by omega,by omega⟩

end Hypertree
