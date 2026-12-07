module

public import SmallShadow

@[expose] public section

namespace Hypertree
open GraphCount

theorem same_support_inside {H:List Triple} {L:List Nat} (nd:L.Nodup) (p:Nat→Bool) :
    (sameSupport L p H).length =
      orderedInside (partA L p) (shadowBool H)+orderedInside (partB L p) (shadowBool H) := by
  let A:=partA L p
  let B:=partB L p
  let QA:=OrderedPairs A (shadowBool H)
  let QB:=OrderedPairs B (shadowBool H)
  have eq : ∀ q,q∈sameSupport L p H ↔ q∈QA++QB := by
    rintro ⟨a,b⟩
    constructor
    · intro H0
      obtain ⟨ha,hb,S,co⟩:=sameSupport_mem.mp H0
      have hSh := (shadowBool_iff H a b).mpr S
      apply List.mem_append.mpr
      cases E:p a
      · have J:p b=false := co.symm.trans E
        exact Or.inr (orderedPairs_mem.mpr ⟨List.mem_filter.mpr ⟨ha,by simp [E]⟩,
          List.mem_filter.mpr ⟨hb,by simp [J]⟩,hSh⟩)
      · have J:p b=true := co.symm.trans E
        exact Or.inl (orderedPairs_mem.mpr ⟨List.mem_filter.mpr ⟨ha,E⟩,List.mem_filter.mpr ⟨hb,J⟩,hSh⟩)
    · intro E
      obtain Y|Y:=List.mem_append.mp E
      · obtain ⟨ha,hb,S⟩:=orderedPairs_mem.mp Y
        obtain ⟨ha,coA⟩:=List.mem_filter.mp ha
        obtain ⟨hb,coB⟩:=List.mem_filter.mp hb
        exact sameSupport_mem.mpr ⟨ha,hb,(shadowBool_iff H a b).mp S,coA.trans coB.symm⟩
      · obtain ⟨ha,hb,S⟩:=orderedPairs_mem.mp Y
        obtain ⟨ha,coA⟩:=List.mem_filter.mp ha
        obtain ⟨hb,coB⟩:=List.mem_filter.mp hb
        have coA':p a=false := by simpa using coA
        have coB':p b=false := by simpa using coB
        exact sameSupport_mem.mpr ⟨ha,hb,(shadowBool_iff H a b).mp S,coA'.trans coB'.symm⟩
  have ndX : (QA++QB).Nodup := List.pairwise_append.mpr
    ⟨(nodup_pairDomain A (nd.filter _)).filter _,(nodup_pairDomain B (nd.filter _)).filter _,by
      intro x hx y hy e
      subst y
      obtain ⟨a,b⟩:=x
      have a0 := (List.mem_filter.mp (orderedPairs_mem.mp hx).1).2
      have a1 := (List.mem_filter.mp (orderedPairs_mem.mp hy).1).2
      change p a=true at a0
      rw [a0] at a1
      contradiction⟩
  have t:=length_le_mem (sameSupport L p H) (QA++QB) (sameSupport_nd nd p H) (fun a h=>(eq a).mp h)
  have u:=length_le_mem (QA++QB) (sameSupport L p H) ndX (fun a h=>(eq a).mpr h)
  have EQ : (sameSupport L p H).length=(QA++QB).length := by omega
  rw [List.length_append,show QA.length=orderedInside A (shadowBool H) from orderedPairs_len A _,
    show QB.length=orderedInside B (shadowBool H) from orderedPairs_len B _] at EQ
  exact EQ

theorem degree_complement_partition (H:List Triple) (L:List Nat) (nd:L.Nodup) :
    orderedInside L (fullCompl H)+orderedInside L (shadowBool H)+L.length=L.length*L.length := by
  have T := tally_ext L
    (fun u=>degree L (fullCompl H) u+degree L (shadowBool H) u+1) (fun _=>L.length)
     (fun a ha=>full_row_partition H L nd a ha)
  rw [tally_add,tally_add,tally_const,tally_const,Nat.mul_one] at T
  exact T

theorem same_support_lower {H:List Triple} {L:List Nat} (nd:L.Nodup) (p:Nat→Bool) :
    L.length*L.length≤2*(sameSupport L p H).length+2*bipartiteDistance L p (fullCompl H)+2*L.length := by
  let A:=partA L p
  let B:=partB L p
  let a:=A.length
  let b:=B.length
  let n:=L.length
  have T: n=a+b := length_partition L p
  have NA:=degree_complement_partition H A (nd.filter _)
  have NB:=degree_complement_partition H B (nd.filter _)
  have AB:=square_cross a b
  have Ex:n*n=a*a+b*b+2*(a*b) := by
    rw [T]
    simp only [Nat.add_mul,Nat.mul_add]
    have e:=Nat.mul_comm b a
    omega
  have d : orderedInside A (fullCompl H)+orderedInside B (fullCompl H)≤bipartiteDistance L p (fullCompl H) := by
    change _≤orderedInside A (fullCompl H)+orderedInside B (fullCompl H)+2*crossAbsent L p (fullCompl H)
    omega
  have U:=same_support_inside (H:=H) nd p
  change orderedInside A (fullCompl H)+orderedInside A (shadowBool H)+a=a*a at NA
  change orderedInside B (fullCompl H)+orderedInside B (shadowBool H)+b=b*b at NB
  change _=orderedInside A (shadowBool H)+orderedInside B (shadowBool H) at U
  change n*n≤2*(sameSupport L p H).length+2*bipartiteDistance L p (fullCompl H)+2*n
  omega

theorem few_mixed {H:List Triple} {n:Nat} (h:SemicycleSaturated n H)
    (hn:0<n) (p:Nat→Bool) :
    4*(mixedEdges p H).length+n*n≤
      8*H.length+66*n+4*(SmallSupport H H n).length+
      2*bipartiteDistance (List.range n) p (fullCompl H) := by
  let L:=List.range n
  let M:=(mixedEdges p H).length
  let S:=(sameSupport L p H).length
  let U:=(SmallSupport H H n).length
  let D:=bipartiteDistance L p (fullCompl H)
  have card := same_support_lower (H:=H) (List.nodup_range (n := n)) p
  simp only [List.length_range] at card
  change n*n≤2*S+2*D+2*n at card
  have E:=global_mixed_charge h.1 h.2.1 p
  change n*(2*M+S)≤4*n*H.length+32*H.length+(2*n)*U at E
  have cap := cycleFree_size_le_pairs h.1 h.2.1
  have Len:(pairDomain L).length=n*n := by
    unfold pairDomain
    rw [pair_list_length]
    simp [L]
  have cap' := List.length_filter_le (fun p=>shadowBool H p.1 p.2) (pairDomain L)
  rw [Len] at cap'
  have cm:H.length≤n*n := Nat.le_trans cap cap'
  have c32:=Nat.mul_le_mul_left 32 cm
  have e1:4*n*H.length=n*(4*H.length) := by ac_rfl
  have e2:32*(n*n)=n*(32*n) := by ac_rfl
  have e3:(2*n)*U=n*(2*U) := by ac_rfl
  have Z : n*(2*M+S)≤n*(4*H.length+32*n+2*U) := by
    rw [e2] at c32
    rw [e1,e3] at E
    simp only [Nat.mul_add] at E ⊢
    omega
  have Z':=Nat.le_of_mul_le_mul_left Z hn
  change 4*M+n*n≤8*H.length+66*n+4*U+2*D
  omega

theorem balance_from_gap (a b D:Nat)
    (H:3*(((a-b)+(b-a))*((a-b)+(b-a)))≤D)
    (T:4*D≤(a+b)*(a+b)) : a+b≤4*a ∧ a+b≤4*b := by
  let c:=(a-b)+(b-a)
  have P:4*(c*c)≤(a+b)*(a+b) := by change 3*(c*c)≤D at H; omega
  have E: (2*c)*(2*c)=4*(c*c) := by
    calc
      _=(2*2)*(c*c) := by ac_rfl
      _=_ := rfl
  rw [←E] at P
  have L : 2*c≤a+b := by
    by_cases hh:2*c≤a+b
    · exact hh
    · have h:a+b<2*c := by omega
      have T0:0<2*c := by omega
      have P0:=Nat.mul_lt_mul_of_pos_left h T0
      have P1:=Nat.mul_le_mul_right (a+b) (Nat.le_of_lt h)
      exact False.elim ((Nat.not_lt_of_ge P) (Nat.lt_of_le_of_lt P1 P0))
  unfold c at L
  omega

/-- Finite stability: for a near-minimizer, almost all edges are
    monochromatic in a nearly balanced partition. -/
theorem saturated_edge_stability {H:List Triple} {n:Nat} (h:SemicycleSaturated n H)
    (hn:4≤n) :
    ∃ p:Nat→Bool,
      let E:=40*H.length+15*n-5*(n*n)
      let L:=List.range n
      3*(imbalance L p*imbalance L p)≤E+6*n ∧
      6*bipartiteDistance L p (fullCompl H)≤21*E+168*n ∧
      (mixedEdges p H).length≤500*(E+n) := by
  obtain ⟨p,A,D⟩:=full_shadow_stability h hn
  let E:=40*H.length+15*n-5*(n*n)
  let L:=List.range n
  let a:=(partA L p).length
  let b:=(partB L p).length
  let m:=H.length
  let z:=bipartiteDistance L p (fullCompl H)
  have Lc : n=a+b := by simpa [L,a,b,partA,partB] using length_partition L p
  have m0:=saturated_lower_15 h
  have E0:40*m+15*n=5*(n*n)+E := by unfold E m; omega
  have m1:8*m≤n*n+E := by omega
  change 3*(imbalance L p*imbalance L p)≤E+6*n at A
  change 6*z≤21*E+168*n at D
  have Zmax:z≤28*(E+n) := by omega
  have Im:imbalance L p*imbalance L p≤2*(E+n) := by omega
  refine ⟨p,A,D,?_⟩
  by_cases near:4*(E+6*n)≤n*n
  · have V:=balance_from_gap a b (E+6*n) (by exact A) (by rwa [←Lc])
    rw [←Lc] at V
    have S:=small_support_bound h V.1 V.2
    change _≤2*(imbalance L p*imbalance L p)+12*z+22*n at S
    have D1 := few_mixed h (by omega) p
    change 4*(mixedEdges p H).length+n*n≤8*m+66*n+4*(SmallSupport H H n).length+2*z at D1
    change (mixedEdges p H).length≤500*(E+n)
    omega
  · have C:=cycleFree_size_le_pairs h.1 h.2.1
    have R := List.length_filter_le (fun p=>shadowBool H p.1 p.2) (pairDomain L)
    have J : (pairDomain L).length=n*n := by
      unfold pairDomain
      rw [pair_list_length]
      simp [L]
    rw [J] at R
    have N := List.length_filter_le (mixedFlag p) H
    have small:(mixedEdges p H).length≤n*n := Nat.le_trans (show _≤_ from N) (Nat.le_trans C R)
    change (mixedEdges p H).length≤500*(E+n)
    omega

end Hypertree
