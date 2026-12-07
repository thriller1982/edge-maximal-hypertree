module

public import MixedLocal

@[expose] public section

namespace Hypertree

theorem comp_eq_of_reach {H:List Triple} {a b:Triple} (h:TightReach H a b) :
    comp H a=comp H b := by
  classical
  unfold comp
  congr 1
  funext x
  cases A:decide (TightReach H a x) <;> cases B:decide (TightReach H b x) <;> try rfl
  · have w := decide_eq_true (reach_trans h (of_decide_eq_true B))
    rw [A] at w
    contradiction
  · have w := decide_eq_true (reach_trans (reach_symm h) (of_decide_eq_true A))
    rw [B] at w
    contradiction

def IsSmallPair (H:List Triple) (n a b:Nat) : Prop :=
  ∃ c,Has H a b c ∧ 16*(comp H (canonical a b c)).length≤n

noncomputable def smallFlag (H:List Triple) (n:Nat) (a b:Nat) : Bool := by
  classical
  exact decide (IsSmallPair H n a b)

noncomputable def SmallSupport (H U:List Triple) (n:Nat) :=
    (pairSupport (List.range n) U).filter fun (a,b)=>smallFlag H n a b

theorem smallFlag_spec {H:List Triple} {n a b:Nat} :
    smallFlag H n a b=true ↔ IsSmallPair H n a b := by
  classical
  simp [smallFlag]

theorem small_pair_iff {H:List Triple} {n a b:Nat} {z:Triple}
    (h:Shadow (comp H z) a b) :
    IsSmallPair H n a b ↔ 16*(comp H z).length≤n := by
  obtain ⟨c,hc⟩:=h
  have R:=mem_comp.mp hc.2
  constructor
  · rintro ⟨d,hd,X⟩
    have h0: Has H a b c := ⟨hc.1,reach_end R⟩
    have T:=reach_trans R (shared_reach h0 hd)
    rwa [comp_eq_of_reach T]
  · intro h
    exact ⟨c,⟨hc.1,reach_end R⟩,(comp_eq_of_reach R) ▸ h⟩

theorem smallSupport_component {H:List Triple} {n:Nat} {z:Triple} (S:16*(comp H z).length≤n) :
    SmallSupport H (comp H z) n=pairSupport (List.range n) (comp H z) := by
  unfold SmallSupport
  apply List.filter_eq_self.mpr
  rintro ⟨a,b⟩ he
  exact smallFlag_spec.mpr ((small_pair_iff (mem_pairSupport.mp he).2.2).mpr S)

theorem support_shadow_cover {U C V:List Triple} {a b:Nat}
    (S:∀ e,e∈U ↔ e∈C ∨ e∈V) : Shadow U a b ↔ Shadow C a b ∨ Shadow V a b := by
  constructor
  · rintro ⟨c,h⟩
    obtain h0|h1:=(S _).mp h.2
    · exact Or.inl ⟨c,h.1,h0⟩
    · exact Or.inr ⟨c,h.1,h1⟩
  · rintro (⟨c,h⟩|⟨c,h⟩)
    · exact ⟨c,h.1,(S _).mpr (Or.inl h.2)⟩
    · exact ⟨c,h.1,(S _).mpr (Or.inr h.2)⟩

theorem same_filter_partition {U C V:List Triple} {L:List Nat} (nd:L.Nodup)
    (S:∀ e,e∈U ↔ e∈C ∨ e∈V) (SP:Separate C V) (p:Nat×Nat→Bool) :
    let f:=fun H=>(pairSupport L H).filter p
    (f U).length=(f C).length+(f V).length := by
  intro f
  have ndX (K:List Triple) : (f K).Nodup := ((nodup_pairDomain L nd).filter _).filter _
  have mem : ∀ q,q∈f U ↔ q∈f C ∨ q∈f V := by
    rintro ⟨a,b⟩
    simp only [f,List.mem_filter,mem_pairSupport,support_shadow_cover S]
    constructor
    · rintro ⟨⟨ha,hb,C|V⟩,P⟩
      · exact Or.inl ⟨⟨ha,hb,C⟩,P⟩
      · exact Or.inr ⟨⟨ha,hb,V⟩,P⟩
    · rintro (⟨⟨ha,hb,C⟩,P⟩|⟨⟨ha,hb,V⟩,P⟩)
      · exact ⟨⟨ha,hb,Or.inl C⟩,P⟩
      · exact ⟨⟨ha,hb,Or.inr V⟩,P⟩
  have app : (f C++f V).Nodup := List.pairwise_append.mpr ⟨ndX C,ndX V,by
    rintro ⟨a,b⟩ hh q hq rfl
    have C0 := (mem_pairSupport.mp (List.mem_filter.mp hh).1).2.2
    have V0 := (mem_pairSupport.mp (List.mem_filter.mp hq).1).2.2
    exact SP a b C0 V0⟩
  have I := length_le_mem (f U) (f C++f V) (ndX U) (fun a ha=>List.mem_append.mpr ((mem a).mp ha))
  have J := length_le_mem (f C++f V) (f U) app (fun a ha=>(mem a).mpr (List.mem_append.mp ha))
  rw [List.length_append] at I J
  omega

theorem filtered_triple_partition {U C V:List Triple} (ndU:U.Nodup)
    (ndC:C.Nodup) (ndV:V.Nodup) (S:∀ e,e∈U ↔ e∈C ∨ e∈V)
    (SP:∀ e∈C,e∉V) (p:Triple→Bool) :
    (U.filter p).length=(C.filter p).length+(V.filter p).length := by
  have mem : ∀ q,q∈U.filter p ↔ q∈C.filter p ∨ q∈V.filter p := by
    intro q
    simp only [List.mem_filter,S q]
    constructor
    · rintro ⟨C|V,hq⟩
      · exact Or.inl ⟨C,hq⟩
      · exact Or.inr ⟨V,hq⟩
    · rintro (⟨C,hq⟩|⟨V,hq⟩)
      · exact ⟨Or.inl C,hq⟩
      · exact ⟨Or.inr V,hq⟩
  have dis : ∀ a∈C.filter p,∀ b∈V.filter p,a≠b := by
    intro a ha b hb eq
    subst b
    exact SP a (List.mem_filter.mp ha).1 (List.mem_filter.mp hb).1
  have app : (C.filter p++V.filter p).Nodup :=
    List.pairwise_append.mpr ⟨ndC.filter _,ndV.filter _,dis⟩
  have I := length_le_mem (U.filter p) _ (ndU.filter _) (fun a ha=>List.mem_append.mpr ((mem a).mp ha))
  have J := length_le_mem _ (U.filter p) app (fun a ha=>(mem a).mpr (List.mem_append.mp ha))
  rw [List.length_append] at I J
  omega

theorem component_mixed_charge {H:List Triple} {n:Nat} {z:Triple} (W:WellFormed n H)
    (F:CycleFree H) (hz:z∈H) (p:Nat→Bool) :
    let C:=comp H z
    n*(2*(mixedEdges p C).length+(sameSupport (List.range n) p C).length) ≤
      4*n*C.length+32*C.length+(2*n)*(SmallSupport H C n).length := by
  intro C
  have A:=Nat.mul_le_mul_left n (mixed_component_bound W hz p)
  have align : n*(4*C.length+2)=4*n*C.length+2*n := by
    rw [Nat.mul_add,Nat.mul_comm n 2]
    have E:n*(4*C.length)=4*n*C.length := by ac_rfl
    rw [E]
  change n*(2*(mixedEdges p C).length+(sameSupport (List.range n) p C).length)≤n*(4*C.length+2) at A
  rw [align] at A
  by_cases small:16*C.length≤n
  · have H0:z∈C := mem_comp.mpr (.refl _ hz)
    have HS:C.length>0 := List.length_pos_of_mem H0
    have Wc : WellFormed n C := ⟨W.1.filter _,fun e he=>W.2 e (reach_end (mem_comp.mp he))⟩
    have R := cycleFree_size_le_pairs Wc (cycleFree_of_subset F (fun _ he=>reach_end (mem_comp.mp he)))
    have D : 1≤(SmallSupport H C n).length := by
      rw [smallSupport_component small]
      change C.length≤(pairSupport (List.range n) C).length at R
      change 1≤(pairSupport (List.range n) C).length
      omega
    have D' := Nat.mul_le_mul_left (2*n) D
    rw [Nat.mul_one] at D'
    omega
  · have D:2*n≤32*C.length := by omega
    omega

@[simp] theorem pairSupport_nil (L:List Nat) : pairSupport L []=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  rintro ⟨a,b⟩ h
  obtain ⟨_,_,c,hc⟩:=mem_pairSupport.mp h
  exact List.not_mem_nil hc.2

theorem global_mixed_charge {H:List Triple} {n:Nat} (W:WellFormed n H)
    (F:CycleFree H) (p:Nat→Bool) :
    n*(2*(mixedEdges p H).length+(sameSupport (List.range n) p H).length)≤
      4*n*H.length+32*H.length+(2*n)*(SmallSupport H H n).length := by
  classical
  let L:=List.range n
  let V0 := fun U:List Triple=>
    n*(2*(mixedEdges p U).length+(sameSupport L p U).length)≤
      4*n*U.length+32*U.length+(2*n)*(SmallSupport H U n).length
  have all : ∀ k (U:List Triple), U.length≤k → U.Nodup →
      (∀ e∈U,e∈H) → (∀ x∈U,∀ y,TightReach H x y→y∈U) → V0 U := by
    intro k
    induction k with
    | zero =>
      intro U uu _ _ _
      have z: U=[] := by cases U with | nil => rfl | cons a U => simp at uu
      subst U
      simp [V0,mixedEdges,sameSupport,SmallSupport]
    | succ k ih =>
      intro U uu ND sub clo
      by_cases is0:U=[]
      · subst U
        simp [V0,mixedEdges,sameSupport,SmallSupport]
      let z:=U.head is0
      let C:=comp H z
      have hzU:z∈U := List.head_mem is0
      have hz:=sub _ hzU
      let V:=U.filter fun e=> !(decide (e∈C))
      have Csub : ∀ e∈C,e∈U := fun _ he=>clo _ hzU _ (mem_comp.mp he)
      have vMem : ∀ e,e∈V ↔ e∈U ∧ e∉C := by
        intro e
        simp [V]
      have Cover : ∀ e,e∈U ↔ e∈C ∨ e∈V := by
        intro e
        constructor
        · intro h
          by_cases hc:e∈C
          · exact Or.inl hc
          · exact Or.inr ((vMem e).mpr ⟨h,hc⟩)
        · rintro (h|h)
          · exact Csub e h
          · exact ((vMem e).mp h).1
      have EdgeDis : ∀ e∈C,e∉V := fun e he hv=>((vMem e).mp hv).2 he
      have ShadowDis : Separate C V := by
        intro a b h
        exact shad_comp_exclusive (z:=z) (fun e he=>sub _ ((vMem _).mp he).1)
          (fun e he=>((vMem _).mp he).2) h
      have VC : ∀ x∈V,∀ y,TightReach H x y→y∈V := by
        intro x xx y hv
        obtain ⟨hx,hn⟩:=(vMem x).mp xx
        exact (vMem y).mpr ⟨clo _ hx _ hv,fun h=>hn (comp_closed h (reach_symm hv))⟩
      have ndC:C.Nodup := W.1.filter _
      have ndV:V.Nodup := ND.filter _
      have Hlen : U.length=C.length+V.length := by
        have E:=filtered_triple_partition ND ndC ndV Cover EdgeDis (fun _=>true)
        have all (Q:List Triple) : Q.filter (fun _=>true)=Q := List.filter_eq_self.mpr (by simp)
        simpa only [all] using E
      have L0:0<C.length := List.length_pos_of_mem (mem_comp.mpr (.refl _ hz))
      have BV:V.length≤k := by omega
      have M:=filtered_triple_partition ND ndC ndV Cover EdgeDis (mixedFlag p)
      have S:=same_filter_partition (List.nodup_range (n := n)) Cover ShadowDis (fun q=>p q.1==p q.2)
      have R:=same_filter_partition (List.nodup_range (n := n)) Cover ShadowDis (fun q=>smallFlag H n q.1 q.2)
      have A:=component_mixed_charge W F hz p
      have B:=ih V BV ndV (fun e he=>sub _ ((vMem _).mp he).1) VC
      change V0 C at A
      unfold V0 at A B ⊢
      change (mixedEdges p U).length=(mixedEdges p C).length+(mixedEdges p V).length at M
      change (sameSupport L p U).length=(sameSupport L p C).length+(sameSupport L p V).length at S
      change (SmallSupport H U n).length=(SmallSupport H C n).length+(SmallSupport H V n).length at R
      rw [M,S,R,Hlen]
      simp only [Nat.mul_add] at A B ⊢
      omega
  exact all H.length H (by omega) W.1 (fun _ h=>h) (fun _ _ _ h=>reach_end h)

end Hypertree
