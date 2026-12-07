module

public import GadgetSeal

@[expose] public section

namespace Hypertree

def OldSealed (N:Nat) (base:List Triple) : Prop :=
  ∀ a b c, a<b → b<c → c<N → (a,b,c)∉base → Seals base a b c

noncomputable def oldNeighbors (N:Nat) (base:List Triple) (c:Nat) :=
  (List.range N).filter fun a=>shadowBool base c a

def OldDegreeBound (N P d:Nat) (base:List Triple) : Prop :=
  ∀ c, N≤c → c<N+P → (oldNeighbors N base c).length≤d

theorem mem_oldNeighbors {N a c:Nat} {base:List Triple} :
    a∈oldNeighbors N base c ↔ a<N ∧ Shadow base c a := by
  simp only [oldNeighbors,List.mem_filter,List.mem_range]
  rw [shadowBool_iff]

def interval (N P:Nat) := (List.range P).map (N+·)

theorem interval_mem {N P c:Nat} : c∈interval N P ↔ N≤c ∧ c<N+P := by
  simp only [interval,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨x,hx,rfl⟩
    omega
  · rintro ⟨H,W⟩
    exact ⟨c-N,by omega,by omega⟩

@[simp] theorem interval_len (N P:Nat) : (interval N P).length=P := by simp [interval]

noncomputable def exceptionalEdges (N P:Nat) (base:List Triple) : List Triple :=
  (interval N P).flatMap fun c=>
    (oldNeighbors N base c).flatMap fun a=>
      (oldNeighbors N base c).map fun b=>(a,b,c)

theorem exception_bound {N P d:Nat} {base:List Triple} (B:OldDegreeBound N P d base) :
    (exceptionalEdges N P base).length≤P*(d*d) := by
  unfold exceptionalEdges
  have h := flatmap_uniform_bound (k:=d*d) (xs:=interval N P) (F:=fun c=>
    (oldNeighbors N base c).flatMap fun a=>(oldNeighbors N base c).map fun b=>(a,b,c)) (by
    intro c hc
    obtain ⟨h1,h2⟩ := interval_mem.mp hc
    have hb := B c h1 h2
    have H := flatmap_uniform_bound (xs:=oldNeighbors N base c)
      (F:=fun a=>(oldNeighbors N base c).map fun b=>(a,b,c)) (k:=d) (by intro a _; simpa using hb)
    exact Nat.le_trans H (Nat.mul_le_mul_right d hb))
  simpa using h

def portalCoverPairs (N Q:Nat) : List (Nat×Nat) :=
  ((interval N Q).flatMap fun a=>(List.range (N+Q)).map fun b=>(a,b)) ++
  ((List.range (N+Q)).flatMap fun a=>(interval N Q).map fun b=>(a,b))

theorem portalCoverPairs_bound (N Q:Nat) :
    (portalCoverPairs N Q).length=2*Q*(N+Q) := by
  unfold portalCoverPairs
  rw [List.length_append,pair_list_length,pair_list_length,interval_len,List.length_range]
  rw [Nat.mul_comm (N+Q) Q,Nat.mul_comm 2 Q,Nat.mul_assoc,Nat.two_mul,Nat.add_comm]
  simp only [Nat.mul_add]

theorem portalCoverPairs_mem {N Q a b:Nat} (A:a<N+Q) (B:b<N+Q) (C:N≤a ∨ N≤b) :
    (a,b)∈portalCoverPairs N Q := by
  unfold portalCoverPairs
  apply List.mem_append.mpr
  obtain C|C:=C
  · exact Or.inl (List.mem_flatMap.mpr ⟨a,interval_mem.mpr ⟨C,A⟩,
      List.mem_map.mpr ⟨b,List.mem_range.mpr B,rfl⟩⟩)
  · exact Or.inr (List.mem_flatMap.mpr ⟨a,List.mem_range.mpr A,
      List.mem_map.mpr ⟨b,interval_mem.mpr ⟨C,B⟩,rfl⟩⟩)

def multiPortalEdges (N:Nat) (H:List Triple) :=
  H.filter fun e=>decide (N≤e.2.1)

theorem multiPortal_bound {N Q:Nat} {H:List Triple}
    (W:WellFormed (N+Q) H) (F:CycleFree H) :
    (multiPortalEdges N H).length≤2*Q*(N+Q) := by
  let K:=multiPortalEdges N H
  have subset : Extends K H := fun _ h=>(List.mem_filter.mp h).1
  have HW : WellFormed (N+Q) K := ⟨W.1.filter _,fun e h=>W.2 e (subset _ h)⟩
  have FC := cycleFree_of_subset F subset
  have hk:=cycleFree_size_le_pairs HW FC
  let L:=List.range (N+Q)
  let S:=pairSupport L K
  have hd : S.Nodup := (nodup_pairDomain L (List.nodup_range (n := _))).filter _
  have hp : ∀ e∈S,e∈portalCoverPairs N Q := by
    intro e he
    obtain ⟨a,b⟩ := e
    obtain ⟨ha,hb,c,V⟩:=mem_pairSupport.mp he
    apply portalCoverPairs_mem (List.mem_range.mp ha) (List.mem_range.mp hb)
    have E : N≤(canonical a b c).2.1 := of_decide_eq_true ((List.mem_filter.mp V.2).2)
    have U := vertex_of_canon_left (show canonical a b c=canonical a b c from rfl)
    have T := vertex_of_canon_mid (show canonical a b c=canonical a b c from rfl)
    have X := (HW.2 _ V.2)
    unfold VertexOf at U T
    have neb := V.1.1
    obtain ⟨O1,O2,O3⟩:=X
    by_cases S0:N≤a
    · exact Or.inl S0
    · right
      obtain k|k|k:=U <;> obtain l|l|l:=T <;> omega
  rw [←portalCoverPairs_bound N Q]; exact Nat.le_trans hk (length_le_mem _ _ hd hp)

/-- Quantitative sparse-completion theorem, stated without appeal to an
    algorithm or unverified enumeration. -/
theorem sparse_completion {N P d:Nat} {base:List Triple}
    (nz:0<N+3*P) (W:WellFormed (N+P) base) (F:CycleFree base)
    (O:OldSealed N base) (B:OldDegreeBound N P d base) :
    ∃ H, EdgeMaximal (N+3*P+2) H ∧ H.length≤
      base.length+P*(2*N)+P*(d*d)+2*(3*P)*(N+3*P)+(N+3*P) := by
  let S:=completeSeed N P base
  obtain ⟨K,Sat,Sub⟩:=exists_saturated_extension (completeSeed_wf W) (completeSeed_cycleFree W F)
  let E:=exceptionalEdges N P base
  let M:=multiPortalEdges N K
  have sub : Extends K (S++E++M) := by
    intro e he
    by_cases h:e∈S
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl h)))
    · obtain ⟨a,b,c⟩:=e
      obtain ⟨ha,hb,hc⟩:=Sat.1.2 _ he
      simp only at ha hb hc
      by_cases p:N≤b
      · exact List.mem_append.mpr (Or.inr (List.mem_filter.mpr ⟨he,decide_eq_true p⟩))
      · by_cases cIsOld:c<N
        · have V := O a b c ha hb cIsOld (fun t=>h (seed_contains_base _ t))
          have E0 := sealed_excludes (fun e he=>Sub e (seed_contains_base e he)) Sat.2.1 V
          rw [canon_sorted ha hb] at E0
          exact False.elim (E0 he)
        · have eq : canonical a b c=(a,b,c) := canon_sorted ha hb
          have V : c<N+P ∧ Shadow base c a ∧ Shadow base c b := by
            apply Classical.byContradiction
            intro inv
            have V := one_port_sealed (by omega : a<N) (by omega : b<N) (by omega : a≠b)
              (by omega : N≤c) hc (eq.symm ▸ h) inv
            exact sealed_excludes Sub Sat.2.1 V (eq.symm ▸ he)
          exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
            (List.mem_flatMap.mpr ⟨c,interval_mem.mpr ⟨by omega,V.1⟩,List.mem_flatMap.mpr
             ⟨a,mem_oldNeighbors.mpr ⟨by omega,V.2.1⟩,List.mem_map.mpr
             ⟨b,mem_oldNeighbors.mpr ⟨by omega,V.2.2⟩,rfl⟩⟩⟩))))
  have HK:=length_le_mem K (S++E++M) Sat.1.1 sub
  have HS:=gadget_seed_bound (N:=N) (P:=P) (base:=base)
  have HE:=exception_bound B
  have HM:=multiPortal_bound (N:=N) (Q:=3*P) Sat.1 Sat.2.1
  have ⟨J,hJ⟩:=saturated_add_star nz Sat
  refine ⟨K++outerStar (N+3*P),J,?_⟩
  rw [hJ]
  simp only [List.length_append] at HK
  change S.length≤_ at HS
  change E.length≤_ at HE
  change M.length≤_ at HM
  omega

end Hypertree
