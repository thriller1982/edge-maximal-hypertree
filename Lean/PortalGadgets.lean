module

public import UniqueList
public import BipartiteLift
public import PortReach

@[expose] public section

namespace Hypertree

def orig (N i:Nat) := N+i
def privU (N P i:Nat) := N+P+2*i
def privW (N P i:Nat) := N+P+2*i+1

noncomputable def gadgetEdges (N P:Nat) (base:List Triple) (i:Nat) : List Triple :=
  ((List.range N).map fun a=>(a,privU N P i,privW N P i)) ++
  (((List.range N).filter fun a=> !(shadowBool base (orig N i) a)).map fun a=>(a,orig N i,privU N P i))

noncomputable def gadgetAll (N P:Nat) (base:List Triple) : List Triple :=
  (List.range P).flatMap (gadgetEdges N P base)

noncomputable def completeSeed (N P:Nat) (base:List Triple) : List Triple :=
  uniqueList (base++gadgetAll N P base)

theorem gadget_mem {N P i:Nat} {base:List Triple} {e:Triple} :
    e∈gadgetEdges N P base i ↔
      (∃ a<N,e=(a,privU N P i,privW N P i)) ∨
      (∃ a<N,¬Shadow base (orig N i) a ∧ e=(a,orig N i,privU N P i)) := by
  simp only [gadgetEdges,List.mem_append,List.mem_map,List.mem_filter,List.mem_range,
    Bool.not_eq_true,←Bool.not_eq_true]
  constructor
  · rintro (⟨a,A,rfl⟩|⟨a,⟨A,B⟩,rfl⟩)
    · exact Or.inl ⟨a,A,rfl⟩
    · have S : ¬Shadow base (orig N i) a := by
        intro H
        have eq := (shadowBool_iff _ _ _).mpr H
        simp [eq] at B
      exact Or.inr ⟨a,A,S,rfl⟩
  · rintro (⟨a,A,rfl⟩|⟨a,A,S,rfl⟩)
    · exact Or.inl ⟨a,A,rfl⟩
    · have B : (!shadowBool base (orig N i) a)=true := by
        cases h:shadowBool base (orig N i) a
        · rfl
        · exact False.elim (S ((shadowBool_iff _ _ _).mp h))
      exact Or.inr ⟨a,⟨A,B⟩,rfl⟩

theorem gadget_sorted {N P i:Nat} {base:List Triple} {e:Triple} (I:i<P)
    (h:e∈gadgetEdges N P base i) :
    e.1<e.2.1 ∧ e.2.1<e.2.2 ∧ e.2.2<N+3*P := by
  obtain ⟨a,ha,rfl⟩|⟨a,ha,_,rfl⟩:=gadget_mem.mp h <;>
    simp only [orig,privU,privW] <;> omega

theorem completeSeed_wf {N P:Nat} {base:List Triple} (W:WellFormed (N+P) base) :
    WellFormed (N+3*P) (completeSeed N P base) := by
  apply wellFormed_uniqueList
  intro e he
  obtain hb|hm:=List.mem_append.mp he
  · have ⟨a,b,c⟩:=W.2 e hb
    exact ⟨a,b,by omega⟩
  · obtain ⟨i,hi,he⟩:=List.mem_flatMap.mp hm
    exact gadget_sorted (List.mem_range.mp hi) he

theorem seed_contains_base {N P:Nat} {base:List Triple} : Extends base (completeSeed N P base) :=
  fun _ he=>uniqueList_mem.mpr (List.mem_append.mpr (Or.inl he))

theorem seed_contains_gadget {N P i:Nat} {base:List Triple} (hi:i<P) :
    Extends (gadgetEdges N P base i) (completeSeed N P base) :=
  fun _ he=>uniqueList_mem.mpr (List.mem_append.mpr (Or.inr
      (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,he⟩)))

theorem gadget_length {N P i:Nat} {base:List Triple} :
    (gadgetEdges N P base i).length≤2*N := by
  unfold gadgetEdges
  simp only [List.length_append,List.length_map,List.length_range]
  have h := List.length_filter_le (fun a=> !(shadowBool base (orig N i) a)) (List.range N)
  rw [List.length_range] at h
  omega

theorem flatmap_uniform_bound {α β:Type} {xs:List α} {F:α→List β} {k:Nat}
    (h:∀ a∈xs,(F a).length≤k) : (xs.flatMap F).length≤xs.length*k := by
  induction xs with
  | nil => simp
  | cons a L ih =>
    have ha:=h a (List.mem_cons_self)
    have ht:=ih (fun b hb=>h b (List.mem_cons_of_mem _ hb))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem gadget_seed_bound {N P:Nat} {base:List Triple} :
    (completeSeed N P base).length≤base.length+P*(2*N) := by
  have h0:=uniqueList_length (base++gadgetAll N P base)
  have h1:=flatmap_uniform_bound (xs:=List.range P) (F:=gadgetEdges N P base)
    (fun _ _=>gadget_length)
  rw [List.length_range] at h1
  change (gadgetAll N P base).length≤P*(2*N) at h1
  rw [List.length_append] at h0
  exact Nat.le_trans h0 (Nat.add_le_add_left h1 _)

/-- Forces every genuine window of one gadget to use its center, one old
    vertex and one of its two opposite-side leaves. -/
theorem gadget_window {N P i:Nat} {base:List Triple} {a b c:Nat} (_hi:i<P)
    (h:Has (gadgetEdges N P base i) a b c) :
    ∃ x y, x<N ∧ (y=privW N P i ∨ (y=orig N i ∧ ¬Shadow base y x))
      ∧ canonical a b c=(x, min y (privU N P i), max y (privU N P i)) := by
  have he:=gadget_mem.mp h.2
  obtain ⟨x,hx,E⟩|⟨x,hx,hno,E⟩:=he
  · refine ⟨x,privW N P i,hx,Or.inl rfl,?_⟩
    have hr:privU N P i≤privW N P i := by unfold privU privW; omega
    simpa only [Nat.min_eq_right hr,Nat.max_eq_left hr] using E
  · refine ⟨x,orig N i,hx,Or.inr ⟨rfl,hno⟩,?_⟩
    have hr:orig N i≤privU N P i := by unfold orig privU; omega
    simpa only [Nat.min_eq_left hr,Nat.max_eq_right hr] using E

theorem gadget_window_perm {N P i:Nat} {base:List Triple} {a b c:Nat} (hi:i<P)
    (h:Has (gadgetEdges N P base i) a b c) :
    ∃ x y, x<N ∧ (y=privW N P i ∨ (y=orig N i ∧ ¬Shadow base y x)) ∧
      ∃ p:Portal.Perm, Portal.permute p (privU N P i,x,y)=(a,b,c) := by
  obtain ⟨x,y,hx,hy,E⟩:=gadget_window hi h
  have hu : N≤privU N P i := by unfold privU; omega
  have hyN : N≤y ∧ y≠privU N P i := by
    obtain rfl|⟨rfl,_⟩:=hy <;> simp only [privU,privW,orig] <;> omega
  have D : Portal.slotSafe (privU N P i,x,y) := by
    change Distinct (privU N P i) x y
    exact ⟨by omega,Ne.symm hyN.2,by omega⟩
  refine ⟨x,y,hx,hy,Portal.perm_exists D h.1 ?_⟩
  rw [E]
  change _=canonical (privU N P i) x y
  rw [canon_rotate]
  rcases Nat.lt_trichotomy y (privU N P i) with ht|ht|ht
  · simp [Nat.min_eq_left (Nat.le_of_lt ht),Nat.max_eq_right (Nat.le_of_lt ht),
      canon_sorted (show x<y by omega) ht]
  · exact False.elim (hyN.2 ht)
  · rw [Portal.canonical_tail_swap x y]
    simp [Nat.min_eq_right (Nat.le_of_lt ht),Nat.max_eq_left (Nat.le_of_lt ht),
      canon_sorted (show x<privU N P i by omega) ht]

theorem gadget_cycleFree {N P i:Nat} {base:List Triple} (hi:i<P) :
    CycleFree (gadgetEdges N P base i) := by
  apply cycleFree_bipartite_lift (v:=privU N P i) (L:=fun a=>decide (a<N))
  intro a b c he
  obtain ⟨x,y,hx,hy,p,E⟩:=gadget_window_perm hi he
  have hn : ¬ y<N := by
    obtain rfl|⟨rfl,_⟩:=hy <;> simp only [privW,orig] <;> omega
  have BoolNe : decide (x<N)≠decide (y<N) := by simp [hx,hn]
  cases p <;> simp [Portal.permute] at E <;> obtain ⟨rfl,rfl,rfl⟩:=E <;>
    unfold BipartiteEdge
  · exact Or.inl ⟨rfl,BoolNe⟩
  · exact Or.inl ⟨rfl,Ne.symm BoolNe⟩
  · exact Or.inr (Or.inl ⟨rfl,BoolNe⟩)
  · exact Or.inr (Or.inr ⟨rfl,BoolNe⟩)
  · exact Or.inr (Or.inl ⟨rfl,Ne.symm BoolNe⟩)
  · exact Or.inr (Or.inr ⟨rfl,Ne.symm BoolNe⟩)


def IsPrivate (N P i a:Nat) := a=privU N P i ∨ a=privW N P i

theorem private_ge {N P i a:Nat} (h:IsPrivate N P i a) : N+P≤a := by
  obtain rfl|rfl:=h <;> simp only [privU,privW] <;> omega

theorem private_unique {N P i j a:Nat}
    (left:IsPrivate N P i a) (right:IsPrivate N P j a) : i=j := by
  obtain h|h:=left <;> obtain q|q:=right <;> simp only [privU,privW] at h q <;> omega

theorem gadget_shadow_split {N P i a b:Nat} {base:List Triple} (hi:i<P)
    (H:Shadow (gadgetEdges N P base i) a b) :
    IsPrivate N P i a ∨ IsPrivate N P i b ∨
    ((a=orig N i ∧ b<N ∧ ¬Shadow base a b) ∨
    (b=orig N i ∧ a<N ∧ ¬Shadow base b a)) := by
  obtain ⟨c,h⟩:=H
  obtain ⟨x,y,hx,hy,p,E⟩:=gadget_window_perm hi h
  cases p <;> simp [Portal.permute] at E <;> obtain ⟨rfl,rfl,rfl⟩:=E
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inr (Or.inl (Or.inl rfl))
  · rcases hy with rfl|⟨rfl,h⟩
    · exact Or.inr (Or.inl (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl,hx,h⟩))
  · exact Or.inr (Or.inl (Or.inl rfl))
  · rcases hy with rfl|⟨rfl,h⟩
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,hx,h⟩))

theorem gadget_private_first {N P i a b:Nat} {base:List Triple} (hi:i<P)
    (H:Shadow (gadgetEdges N P base i) a b) (A:N+P≤a) : IsPrivate N P i a := by
  obtain ⟨c,h⟩:=H
  obtain ⟨x,y,hx,hy,p,E⟩:=gadget_window_perm hi h
  cases p <;> simp [Portal.permute] at E <;> obtain ⟨rfl,rfl,rfl⟩:=E
  · exact Or.inl rfl
  · exact Or.inl rfl
  · omega
  · omega
  · obtain rfl|⟨rfl,_⟩:=hy
    · exact Or.inr rfl
    · unfold orig at A; omega
  · obtain rfl|⟨rfl,_⟩:=hy
    · exact Or.inr rfl
    · unfold orig at A; omega

theorem separate_gadget_base {N P i:Nat} {base:List Triple} (hi:i<P)
    (W:WellFormed (N+P) base) : Separate base (gadgetEdges N P base i) := by
  intro a b h S
  obtain ⟨c,hc⟩:=h
  have A:=has_vertices_bounded W hc
  obtain E|E|E|E:=gadget_shadow_split hi S
  · have T:=private_ge E; omega
  · have T:=private_ge E; omega
  · exact E.2.2 ⟨c,hc⟩
  · exact E.2.2 (shadow_symm ⟨c,hc⟩)

theorem separate_gadgets {N P i j:Nat} {base:List Triple} (hi:i<P) (hj:j<P) (neq:i≠j) :
    Separate (gadgetEdges N P base i) (gadgetEdges N P base j) := by
  intro a b L R
  obtain E|E|E|E:=gadget_shadow_split hi L
  · exact neq (private_unique E (gadget_private_first hj R (private_ge E)))
  · exact neq (private_unique E (gadget_private_first hj (shadow_symm R) (private_ge E)))
  · obtain T|T|T|T:=gadget_shadow_split hj R
    · have B:=private_ge T
      have A:=E.1
      unfold orig at A
      omega
    · have B:=private_ge T; omega
    · have A:=E.1
      have B:=T.1
      unfold orig at A B
      exact neq (by omega)
    · have B:=T.2.1
      have A:=E.1
      unfold orig at A
      omega
  · obtain T|T|T|T:=gadget_shadow_split hj R
    · have B:=private_ge T; omega
    · have B:=private_ge T
      have A:=E.1
      unfold orig at A
      omega
    · have A:=E.1
      have B:=T.2.1
      unfold orig at A
      omega
    · have A:=E.1
      have B:=T.1
      unfold orig at A B
      exact neq (by omega)

theorem shadow_flatmap {α:Type} {L:List α} {f:α→List Triple} {a b:Nat}
    (h:Shadow (L.flatMap f) a b) : ∃ x∈L,Shadow (f x) a b := by
  obtain ⟨c,h⟩:=h
  obtain ⟨x,hx,hy⟩:=List.mem_flatMap.mp h.2
  exact ⟨x,hx,c,h.1,hy⟩

theorem cycleFree_gadgets {N P:Nat} {base:List Triple} {L:List Nat}
    (nd:L.Nodup) (B:∀ i∈L,i<P) : CycleFree (L.flatMap (gadgetEdges N P base)) := by
  induction L with
  | nil =>
    intro a s t
    have h := t.2.1
    have W := three_windows_if_cycle t
    cases s with
    | nil => simp [windows] at W
    | cons x s =>
      cases s with
      | nil => simp [windows] at W
      | cons y s =>
        exact List.not_mem_nil h.1.2
  | cons i T ih =>
    obtain ⟨ne,nt⟩:=List.nodup_cons.mp nd
    have hi:=B i (List.mem_cons_self)
    have BT:∀ j∈T,j<P := fun j hj=>B j (List.mem_cons_of_mem _ hj)
    change CycleFree (gadgetEdges N P base i++T.flatMap (gadgetEdges N P base))
    apply cycleFree_append (hH:=gadget_cycleFree hi) (hK:=ih nt BT)
    intro a b h z
    obtain ⟨j,hj,S⟩ := shadow_flatmap z
    exact separate_gadgets hi (BT j hj) (fun q=>ne (q.symm ▸ hj)) a b h S

theorem completeSeed_cycleFree {N P:Nat} {base:List Triple}
    (W:WellFormed (N+P) base) (F:CycleFree base) : CycleFree (completeSeed N P base) := by
  apply cycleFree_uniqueList
  apply cycleFree_append (hH:=F) (hK:=cycleFree_gadgets (List.nodup_range (n := P)) (fun _ h=>List.mem_range.mp h))
  intro a b h z
  obtain ⟨i,hi,hs⟩ := shadow_flatmap z
  exact separate_gadget_base (List.mem_range.mp hi) W a b h hs

end Hypertree
