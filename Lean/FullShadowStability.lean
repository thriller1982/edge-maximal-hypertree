module

public import PartitionStability
public import PortSkeleton

@[expose] public section

namespace Hypertree
open GraphCount

def OrderedPairs (L:List Nat) (g:Nat→Nat→Bool) : List (Nat×Nat) :=
    (pairDomain L).filter fun (a,b)=>g a b

theorem orderedPairs_mem {L:List Nat} {g:Nat→Nat→Bool} {a b:Nat} :
    (a,b)∈OrderedPairs L g ↔ a∈L ∧ b∈L ∧ g a b=true := by
  simp [OrderedPairs,mem_pairDomain,and_assoc]

theorem orderedPairs_len (L:List Nat) (g:Nat→Nat→Bool) :
    (OrderedPairs L g).length=orderedInside L g := by
  unfold orderedInside OrderedPairs
  rw [←Nat.one_mul ((List.filter _ _).length),←psum_const,←psum_select,psum_domain]
  apply tally_ext
  intro a _
  exact (degree_tally L g a).symm

def Bicolor (p:Nat→Bool) (a b:Nat) := p a != p b

def Mismatch (p:Nat→Bool) (g:Nat→Nat→Bool) (a b:Nat) := g a b != Bicolor p a b

theorem degree_ext_row (L:List Nat) (g h:Nat→Nat→Bool) (a:Nat)
    (E:∀ b∈L,g a b=h a b) : degree L g a=degree L h a := by
  rw [degree_tally,degree_tally]
  exact tally_ext _ _ _ (by intro x hx; rw [E x hx])

theorem discrepancy_count (L:List Nat) (p:Nat→Bool) (g:Nat→Nat→Bool)
    (sym:∀ a b,g a b=g b a) :
    orderedInside L (Mismatch p g)=bipartiteDistance L p g := by
  let A:=partA L p
  let B:=partB L p
  let M:=Mismatch p g
  have SYM : ∀ a b,M a b=M b a := by
    intro a b
    unfold M Mismatch Bicolor
    rw [sym a b]
    cases p a <;> cases p b <;> simp
  have Ab : ∀ a∈A,p a=true := fun _ ha=>(List.mem_filter.mp ha).2
  have Bb : ∀ a∈B,p a=false := fun a hb=>by have h:(!(p a))=true := (List.mem_filter.mp hb).2; simpa using h
  have AA : orderedInside A M=orderedInside A g := by
    apply tally_ext
    intro a ha
    exact degree_ext_row _ _ _ _ (by intro b hb; simp [M,Mismatch,Bicolor,Ab a ha,Ab b hb])
  have BB : orderedInside B M=orderedInside B g := by
    apply tally_ext
    intro a ha
    exact degree_ext_row _ _ _ _ (by intro b hb; simp [M,Mismatch,Bicolor,Bb a ha,Bb b hb])
  have BA : ∀ b∈B, degree A M b=degree A (fun x y=> !(g x y)) b := by
    intro b hb
    exact degree_ext_row _ _ _ _ (by intro a ha; simp [M,Mismatch,Bicolor,Bb b hb,Ab a ha])
  have S := tally_ext B (fun b=>degree A g b+degree A M b) (fun _=>A.length) (by
    intro b hb
    change degree A g b+degree A M b=A.length
    rw [BA b hb]
    exact (length_partition A (g b)).symm)
  rw [tally_add,tally_const] at S
  change crossPresent L p g+crossPresent L p M=B.length*A.length at S
  rw [Nat.mul_comm] at S
  have EQ : crossPresent L p M=crossAbsent L p g := by
    have R : crossAbsent L p g=A.length*B.length-crossPresent L p g := rfl
    omega
  have H:=partition_degrees L M p SYM
  change orderedInside L M=orderedInside A M+orderedInside B M+2*crossPresent L p M at H
  rw [AA,BB,EQ] at H
  exact H

def Isolated (H:List Triple) (e:Triple) := ∀ f, ¬Adj H e f
noncomputable def isolatedEdges (H:List Triple) : List Triple := by
  classical
  exact H.filter fun e=>decide (Isolated H e)

def boundaryPairs (e:Triple) : List (Nat×Nat) :=
  let (a,b,c):=e
  [(a,b),(b,a),(a,c),(c,a),(b,c),(c,b)]

theorem boundary_mem_as_has {H:List Triple} {n:Nat} (W:WellFormed n H) {e:Triple}
    (H0:e∈H) {a b:Nat} (M:(a,b)∈boundaryPairs e) :
    ∃ c,Has H a b c ∧ canonical a b c=e := by
  obtain ⟨x,y,z⟩:=e
  obtain ⟨A,B,_⟩:=W.2 _ H0
  change x<y at A
  change y<z at B
  have H:Has H x y z := ⟨⟨by omega,by omega,by omega⟩,canon_sorted A B |>.symm ▸ H0⟩
  have E:=canon_sorted A B
  simp only [boundaryPairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at M
  obtain ⟨E1,E2⟩|⟨E1,E2⟩|⟨E1,E2⟩|⟨E1,E2⟩|⟨E1,E2⟩|⟨E1,E2⟩:=M <;> subst a <;> subst b
  · exact ⟨z,H,E⟩
  · exact ⟨z,has_swap H,(canon_swap y x z).trans E⟩
  · exact ⟨y,swap_has_tail H,(canonical_tail_swap_for_stability x z y).trans E⟩
  · exact ⟨y,has_rotate (has_rotate H),(canon_rotate z x y).trans E⟩
  · exact ⟨x,has_rotate H,(canon_rotate x y z).symm.trans E⟩
  · exact ⟨x,has_rev H,(canon_rev z y x).trans E⟩
where
  canonical_tail_swap_for_stability (a b c:Nat) : canonical a b c=canonical a c b :=
    (canon_rev a b c).trans ((canon_rotate c b a).trans (canon_rotate b a c))

theorem pair_to_boundary {H:List Triple} {a b c:Nat} (M:Has H a b c) :
    (a,b)∈boundaryPairs (canonical a b c) := by
  have ha:=vertex_of_canon_left (show canonical a b c=canonical a b c from rfl)
  have hb:=vertex_of_canon_mid (show canonical a b c=canonical a b c from rfl)
  have U:=M.1.1
  generalize EQ:canonical a b c=e at *
  obtain ⟨x,y,z⟩:=e
  simp only [VertexOf] at ha hb
  simp only [boundaryPairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;> simp_all

theorem adj_from_shared {H:List Triple} {a b c d:Nat} (h:Has H a b c) (k:Has H a b d)
    (neq:canonical a b c≠canonical a b d) :
    Adj H (canonical a b c) (canonical a b d) :=
  ⟨neq,c,a,b,d,has_rotate (has_rotate h),k,(canon_rotate c a b),rfl⟩

theorem isolated_forces_same {H:List Triple} {a b c d:Nat} (h:Has H a b c)
    (k:Has H a b d) (iso:Isolated H (canonical a b c)) :
    canonical a b c=canonical a b d :=
  Classical.byContradiction (fun neq=>iso _ (adj_from_shared h k neq))

theorem isolated_pair_g {H:List Triple} {a b c:Nat} (hx:Has H a b c) (I:Isolated H (canonical a b c)) :
    shadowCompl H a b=true := by
  apply (compl_iff H a b).mpr
  refine ⟨hx.1.1,?_⟩
  rintro ⟨d,f,hh,AJ⟩
  exact I f ((isolated_forces_same hx hh I).symm ▸ AJ)

def chosenInternalPair (p:Nat→Bool) (e:Triple) : Nat×Nat :=
    if p e.1=p e.2.1 then (e.1,e.2.1) else
    if p e.1=p e.2.2 then (e.1,e.2.2) else (e.2.1,e.2.2)

theorem chosenInternalPair_witness (p:Nat→Bool) (e:Triple) :
    chosenInternalPair p e∈boundaryPairs e ∧
    p (chosenInternalPair p e).1=p (chosenInternalPair p e).2 := by
  obtain ⟨a,b,c⟩:=e
  unfold chosenInternalPair boundaryPairs
  simp only []
  by_cases A:p a=p b
  · simp [A]
  · by_cases B:p a=p c
    · rw [ite_eq_right A,ite_eq_left B]
      simp [B]
    · have P:p b=p c := by cases ha:p a <;> cases hb:p b <;> cases hc:p c <;> simp_all
      rw [ite_eq_right A,ite_eq_right B]
      simp [P]

theorem isolated_edges_len {H:List Triple} {n:Nat} (W:WellFormed n H) (p:Nat→Bool) :
    (isolatedEdges H).length≤orderedInside (partA (List.range n) p) (shadowCompl H)+
      orderedInside (partB (List.range n) p) (shadowCompl H) := by
  classical
  let I:=isolatedEdges H
  let F:=chosenInternalPair p
  let L:=List.range n
  let G:=shadowCompl H
  let A:=partA L p
  let B:=partB L p
  have hE : ∀ e∈I,e∈H ∧ Isolated H e := by
    intro e he
    have gg := List.mem_filter.mp he
    exact ⟨gg.1,of_decide_eq_true gg.2⟩
  have hinj : ∀ e∈I, ∀ f∈I,F e=F f→e=f := by
    intro e he f hf eq
    let a:=(F e).1
    let b:=(F e).2
    have e0 : (a,b)=F e := Prod.eta _
    have e1 : (a,b)=F f := e0.trans eq
    have E: (a,b)∈boundaryPairs e := e0.symm ▸ (chosenInternalPair_witness p e).1
    have M: (a,b)∈boundaryPairs f := e1.symm ▸ (chosenInternalPair_witness p f).1
    obtain ⟨c,hc,hce⟩:=boundary_mem_as_has W (hE e he).1 E
    obtain ⟨d,hd,hdf⟩:=boundary_mem_as_has W (hE f hf).1 M
    exact hce.symm.trans ((isolated_forces_same hc hd (hce.symm ▸ (hE e he).2)).trans hdf)
  have nd:I.Nodup := W.1.filter _
  have ndf:(I.map F).Nodup := List.pairwise_map.mpr
    (nd.imp_of_mem (fun he hf ne E=>ne (hinj _ he _ hf E)))
  have sub : ∀ f∈I.map F,f∈OrderedPairs A G++OrderedPairs B G := by
    intro x hx
    obtain ⟨e,he,rfl⟩:=List.mem_map.mp hx
    let a:=(F e).1
    let b:=(F e).2
    have e0 : (a,b)=F e := Prod.eta _
    have ⟨hp,eq⟩:=chosenInternalPair_witness p e
    have E: (a,b)∈boundaryPairs e := e0.symm ▸ hp
    obtain ⟨c,hc,hce⟩:=boundary_mem_as_has W (hE e he).1 E
    have G0:=isolated_pair_g hc (hce.symm ▸ (hE e he).2)
    have ⟨ha,hb,_⟩:=has_vertices_bounded W hc
    rw [←e0]
    apply List.mem_append.mpr
    cases Z:p a
    · have X:p b=false := eq.symm.trans Z
      exact Or.inr (orderedPairs_mem.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr ha,by simp [Z]⟩,
        List.mem_filter.mpr ⟨List.mem_range.mpr hb,by simp [X]⟩,G0⟩)
    · have X:p b=true := eq.symm.trans Z
      exact Or.inl (orderedPairs_mem.mpr ⟨List.mem_filter.mpr ⟨List.mem_range.mpr ha,Z⟩,
        List.mem_filter.mpr ⟨List.mem_range.mpr hb,X⟩,G0⟩)
  have L:=length_le_mem (I.map F) _ ndf sub
  rw [List.length_map,List.length_append,orderedPairs_len,orderedPairs_len] at L
  exact L

noncomputable def FullOnly (H:List Triple) (a b:Nat) :=
  shadowBool H a b && !(nonisoBool H a b)

theorem len_fullOnly {H:List Triple} {n:Nat} (_W:WellFormed n H) :
    (OrderedPairs (List.range n) (FullOnly H)).length≤6*(isolatedEdges H).length := by
  classical
  let L:=List.range n
  let P:=OrderedPairs L (FullOnly H)
  have nd:P.Nodup := (nodup_pairDomain L (List.nodup_range (n := _))).filter _
  have sub : ∀ p∈P,p∈(isolatedEdges H).flatMap boundaryPairs := by
    intro p hp
    obtain ⟨a,b⟩:=p
    obtain ⟨_,_,hp⟩:=orderedPairs_mem.mp hp
    have e := Bool.and_eq_true_iff.mp hp
    obtain ⟨c,hc⟩:=(shadowBool_iff H a b).mp e.1
    have no : ¬NonIsoShadow H a b := by
      intro s
      have R := (noniso_iff H a b).mpr s
      simp [R] at e
    have ISO : Isolated H (canonical a b c) := fun f he=>no ⟨c,f,hc,he⟩
    exact List.mem_flatMap.mpr ⟨_,List.mem_filter.mpr ⟨hc.2,decide_eq_true ISO⟩,pair_to_boundary hc⟩
  have a:=length_le_mem P _ nd sub
  have b:=Portal.flatmap_const_length (isolatedEdges H) boundaryPairs 6 (by intro e _; cases e with | mk x y => cases y; rfl)
  rw [b,Nat.mul_comm] at a
  exact a

theorem mismatch_full_le (H:List Triple) (n:Nat) (p:Nat→Bool) :
    orderedInside (List.range n) (Mismatch p (fullCompl H))≤
      orderedInside (List.range n) (Mismatch p (shadowCompl H))+
        (OrderedPairs (List.range n) (FullOnly H)).length := by
  let L:=List.range n
  let A:=OrderedPairs L (Mismatch p (fullCompl H))
  let B:=OrderedPairs L (Mismatch p (shadowCompl H))
  let C:=OrderedPairs L (FullOnly H)
  have nd:A.Nodup := (nodup_pairDomain L (List.nodup_range (n := n))).filter _
  have S : ∀ p∈A,p∈B++C := by
    intro x hx
    obtain ⟨a,b⟩:=x
    obtain ⟨ha,hb,K⟩:=orderedPairs_mem.mp hx
    apply List.mem_append.mpr
    by_cases eq:fullCompl H a b=shadowCompl H a b
    · change (fullCompl H a b != Bicolor p a b)=true at K
      rw [eq] at K
      exact Or.inl (orderedPairs_mem.mpr ⟨ha,hb,K⟩)
    · have N:a≠b := by
        intro e
        subst b
        exact eq (by simp [fullCompl,shadowCompl])
      have A1 : fullCompl H a b=false := by
        cases h:fullCompl H a b
        · rfl
        · obtain ⟨NE,H0⟩:=(fullCompl_iff H a b).mp h
          have s := (compl_iff H a b).mpr ⟨NE,fun H=>by obtain ⟨c,f,hc,hf⟩:=H; exact H0 ⟨c,hc⟩⟩
          exact False.elim (eq (h.trans s.symm))
      have A2 : shadowCompl H a b=true := by
        cases h:shadowCompl H a b
        · exact False.elim (eq (A1.trans h.symm))
        · rfl
      have Hd : shadowBool H a b=true := by
        cases s:shadowBool H a b
        · simp [fullCompl,N,s] at A1
        · rfl
      have Hk : nonisoBool H a b=false := by
        cases s:nonisoBool H a b
        · rfl
        · simp [shadowCompl,s] at A2
      exact Or.inr (orderedPairs_mem.mpr ⟨ha,hb,by simp [FullOnly,Hd,Hk]⟩)
  have t:=length_le_mem A _ nd S
  rw [List.length_append] at t
  exact orderedPairs_len L _ ▸ (orderedPairs_len L _ ▸ t)

theorem full_shadow_stability {n:Nat} {H:List Triple}
    (h:SemicycleSaturated n H) (hn:4≤n) :
    ∃ p:Nat→Bool,
      let L:=List.range n
      let E:=40*H.length+15*n-5*(n*n)
      3*(imbalance L p*imbalance L p)≤E+6*n ∧
      6*bipartiteDistance L p (fullCompl H)≤21*E+168*n := by
  obtain ⟨p,A,_,B⟩:=saturated_shadow_stability h hn
  let L:=List.range n
  let g:=shadowCompl H
  let G:=fullCompl H
  have D:=isolated_edges_len h.1 p
  have E:=len_fullOnly h.1
  have T:=mismatch_full_le H n p
  rw [discrepancy_count L p G (fullCompl_symm H),discrepancy_count L p g (shadowCompl_symm H)] at T
  have aux : orderedInside (partA L p) g+orderedInside (partB L p) g≤bipartiteDistance L p g := by
    unfold bipartiteDistance; omega
  simp only [L,G,g] at T aux
  exact ⟨p,A,by omega⟩

end Hypertree
