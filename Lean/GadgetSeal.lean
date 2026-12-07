module

public import PortalGadgets

@[expose] public section

namespace Hypertree

def Seals (H:List Triple) (a b c:Nat) : Prop :=
  ∃ x s,Semicycle (canonical a b c::H) x s

theorem gadget_universal {N P i a:Nat} {base:List Triple} (I:i<P) (A:a<N) :
    Has (completeSeed N P base) a (privU N P i) (privW N P i) := by
  have ht:a<privU N P i := by unfold privU; omega
  have hv:privU N P i<privW N P i := by unfold privU privW; omega
  refine ⟨⟨by omega,by omega,by omega⟩,?_⟩
  rw [canon_sorted ht hv]
  exact seed_contains_gadget I _ (gadget_mem.mpr (Or.inl ⟨a,A,rfl⟩))

theorem gadget_partial {N P i a:Nat} {base:List Triple} (I:i<P) (A:a<N)
    (non:¬Shadow base (orig N i) a) :
    Has (completeSeed N P base) a (orig N i) (privU N P i) := by
  have ht:a<orig N i := by unfold orig; omega
  have hv:orig N i<privU N P i := by unfold orig privU; omega
  refine ⟨⟨by omega,by omega,by omega⟩,?_⟩
  rw [canon_sorted ht hv]
  exact seed_contains_gadget I _ (gadget_mem.mpr (Or.inr ⟨a,A,non,rfl⟩))

theorem shared_port_seals {H:List Triple} {a b c u:Nat} (NE:a≠b)
    (A:Has H a u c) (B:Has H u c b) (M:canonical a b c∉H) : Seals H a b c := by
  have e : canonical c b a=canonical a b c := canon_rev c b a
  have D:Distinct c b a := ⟨B.1.2.2,Ne.symm A.1.2.1,Ne.symm NE⟩
  have V : validWindows H [a,u,c,b] := ⟨A,B,True.intro⟩
  have N : [a,u,c,b].Nodup := by
    simp [A.1.1,A.1.2.1,A.1.2.2,B.1.2.1,B.1.2.2,NE]
  have S := valid_vertex_close [u] V N (e.symm ▸ M) D
  exact ⟨_,_,e ▸ S⟩

theorem asymmetric_port_seals {N P i a b:Nat} {base:List Triple}
    (I:i<P) (A:a<N) (B:b<N) (NE:a≠b) (non:¬Shadow base (orig N i) b)
    (M:canonical a b (orig N i)∉completeSeed N P base) :
    Seals (completeSeed N P base) a b (orig N i) := by
  let u:=privU N P i
  let w:=privW N P i
  let x:=orig N i
  have hA := swap_has_tail (gadget_universal (base:=base) I A)
  have hB := has_rev (gadget_universal (base:=base) I B)
  have hX := has_rotate (has_rotate (gadget_partial (base:=base) I B non))
  have V : validWindows (completeSeed N P base) [a,w,u,b,x] :=
    ⟨hA,hB,hX,True.intro⟩
  have B0 : N≤x := by unfold x orig; omega
  have B1 : x<u := by unfold x u orig privU; omega
  have B2 : u<w := by unfold u w privU privW; omega
  have ND : [a,w,u,b,x].Nodup := by
    dsimp [w,u,x] at B0 B1 B2 ⊢
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,
      and_true]
    repeat' first | constructor | exact not_false | exact NE | (simp only [privU,privW,orig] at *; omega)
  have D : Distinct b x a := ⟨by dsimp [x] at B0 ⊢; omega,Ne.symm NE,by dsimp [x] at B0 ⊢; omega⟩
  have E:canonical b x a=canonical a b x := (canon_rotate a b x).symm
  have S := valid_vertex_close [w,u] V ND (E.symm ▸ M) D
  exact ⟨_,_,E ▸ S⟩

theorem private_of_range {N P c:Nat} (h:N+P≤c) (hc:c<N+3*P) :
    ∃ i<P,IsPrivate N P i c := by
  let t:=c-(N+P)
  let i:=t/2
  have E:2*i+t%2=t := Nat.div_add_mod t 2
  have hi:i<P := by
    have T:t<2*P := by unfold t; omega
    unfold i
    omega
  refine ⟨i,hi,?_⟩
  have R:t%2<2 := Nat.mod_lt t (by decide)
  by_cases M:t%2=0
  · left
    unfold privU
    unfold t at E
    omega
  · right
    unfold privW
    unfold t at E M
    omega

theorem one_port_sealed {N P a b c:Nat} {base:List Triple}
    (A:a<N) (B:b<N) (NE:a≠b) (C:N≤c) (BC:c<N+3*P)
    (M:canonical a b c∉completeSeed N P base)
    (bad:¬(c<N+P ∧ Shadow base c a ∧ Shadow base c b)) :
    Seals (completeSeed N P base) a b c := by
  by_cases T:c<N+P
  · let i := c-N
    have hi:i<P := by unfold i; omega
    have e : c=orig N i := by unfold i orig; omega
    rw [e] at M bad ⊢
    by_cases sa:Shadow base (orig N i) a
    · have sb : ¬Shadow base (orig N i) b := fun sb=>bad ⟨e ▸ T,sa,sb⟩
      exact asymmetric_port_seals hi A B NE sb M
    · by_cases sb:Shadow base (orig N i) b
      · unfold Seals
        rw [canon_swap a b] at M ⊢
        exact asymmetric_port_seals hi B A (Ne.symm NE) sa M
      · have ha := swap_has_tail (gadget_partial hi A sa)
        have hb := has_rotate (swap_has_tail (gadget_partial hi B sb))
        exact shared_port_seals NE ha hb M
  · obtain ⟨i,hi,ret⟩ := private_of_range (by omega : N+P≤c) BC
    obtain rfl|rfl:=ret
    · have ha := swap_has_tail (gadget_universal (base:=base) hi A)
      have hb := has_rotate (swap_has_tail (gadget_universal (base:=base) hi B))
      exact shared_port_seals NE ha hb M
    · have ha := gadget_universal (base:=base) hi A
      have hb := has_rotate (gadget_universal (base:=base) hi B)
      exact shared_port_seals NE ha hb M

end Hypertree
