module

public import ClippedCost

@[expose] public section

namespace Hypertree.GraphCount

theorem clipped_graph_budget (L:List Nat) (g:Nat→Nat→Bool) (s t:Nat→Nat) (Q:Nat)
    (sym:∀ a b,g a b=g b a) (ND:L.Nodup)
    (S:∀ a∈L, 0<degree L g a → s a*max 5 (degree L g a)=Q)
    (T:∀ a∈L, 0<degree L g a → t a*degree L g a=Q) :
      2*((Q*Q)*tally L (degree L g))+5*tally L (fun a=>tally L (sharpPair L g s a))≤
      2*(Q*tally L (fun a=>tally L (natWeight L g s a)))+7*((Q*Q)*L.length) := by
  let D:=degree L g
  let K:=Q*Q
  let E:=fun a b=>if g a b then 1 else 0
  let R:=fun a b=>if g a b then D a*(s b*s b) else 0
  let X:=fun a b=>if g a b then s a*D b else 0
  let B:=fun a b=>if g a b then t a else 0
  let t2:=fun (f:Nat→Nat→Nat)=>tally L (fun a=>tally L (f a))
  let W:=tally L (fun a=>tally L (natWeight L g s a))
  let F:=tally L (fun a=>tally L (sharpPair L g s a))
  have Gcount:t2 E=tally L D := by
    apply tally_ext
    intro a _
    exact (degree_tally L g a).symm
  have pair (a b:Nat) (ha:a∈L) (hb:b∈L) :
      4*K*E a b+5*(R a b+R b a)≤2*Q*(X a b+X b a)+5*Q*(B a b+B b a) := by
    cases h:g a b
    · have h':g b a=false := (sym b a).trans h
      simp [E,R,X,B,h,h']
    · have h':g b a=true := (sym b a).trans h
      have aa:0<D a := List.length_pos_of_mem (List.mem_filter.mpr ⟨hb,h⟩)
      have bb:0<D b := List.length_pos_of_mem (List.mem_filter.mpr ⟨ha,h'⟩)
      have Y:=clipped_pair_cost aa bb (S a ha aa) (S b hb bb) (T a ha aa) (T b hb bb)
      simp only [K,E,R,X,B,h,h',ite_true,Nat.mul_one]
      rw [Nat.mul_comm (s a) (D b),Nat.mul_comm (s b) (D a),Nat.add_comm (D b*(s a)) (D a*(s b))]
      exact Y
  have hadd (f k:Nat→Nat→Nat) : t2 (fun a b=>f a b+k a b)=t2 f+t2 k := by
    dsimp [t2]
    rw [tally_ext L _ _ (fun a _=>tally_add L (f a) (k a)),tally_add]
  have hmul (q:Nat) (f:Nat→Nat→Nat) : t2 (fun a b=>q*f a b)=q*t2 f := by
    dsimp [t2]
    rw [tally_ext L _ _ (fun a _=>tally_mul L q (f a)),tally_mul]
  have hflip (f:Nat→Nat→Nat) : t2 (fun a b=>f b a)=t2 f := (tally_swap L L f).symm
  have sum : t2 (fun a b=>4*K*E a b+5*(R a b+R b a))≤
      t2 (fun a b=>2*Q*(X a b+X b a)+5*Q*(B a b+B b a)) :=
    tally_mono L _ _ (fun a ha=>tally_mono L _ _ (fun b hb=>pair a b ha hb))
  rw [hadd,hmul (4*K),hmul 5,hadd,hflip R,hadd,hmul (2*Q),hmul (5*Q),
    hadd,hadd,hflip X,hflip B,Gcount] at sum
  have diag : W+tally L (fun a=>s a*D a)=t2 X := by
    rw [←tally_add]
    apply tally_ext
    intro a ha
    have row:=tally_weight_row L g s sym ND a ha
    have X0 : s a*tally (L.filter (g a)) D=tally L (X a) := by
      unfold X
      rw [tally_select,tally_mul]
    exact row.trans X0
  have wcap : tally L (fun a=>s a*D a)≤Q*L.length := by
    rw [Nat.mul_comm]
    apply tally_bound
    intro a aL
    by_cases pos:0<D a
    · have y := Nat.mul_le_mul_left (s a) (Nat.le_max_right 5 (D a))
      rwa [S a aL pos] at y
    · have zero:D a=0 := by omega
      rw [zero,Nat.mul_zero]
      exact Nat.zero_le _
  have bcap:t2 B≤Q*L.length := by
    have id : t2 B=tally L (fun a=>t a*D a) := by
      apply tally_ext
      intro a _
      unfold B
      rw [tally_select,tally_const,Nat.mul_comm]
      rfl
    rw [id,Nat.mul_comm]
    apply tally_bound
    intro a ha
    by_cases pos:0<D a
    · rw [T a ha pos]
      exact Nat.le_refl _
    · have zero:D a=0 := by omega
      rw [zero,Nat.mul_zero]
      exact Nat.zero_le _
  have fcap:F≤t2 R := by
    have h1 : F≤tally L (fun a=>tally L (fun b=>codeg L g a b*(s a*s b))) := by
      apply tally_mono
      intro a _
      apply tally_mono
      intro b _
      by_cases h:a=b <;> simp [h,sharpPair]
    rw [sum_square_common L g s sym] at h1
    exact Nat.le_trans h1 (square_to_degrees L g s)
  have pure (k u:Nat):k*(u+u)=2*(k*u) := by rw [Nat.mul_add,Nat.two_mul]
  rw [pure 5,pure (2*Q),pure (5*Q)] at sum
  have Wbd := Nat.mul_le_mul_left Q wcap
  have Bbd := Nat.mul_le_mul_left Q bcap
  have diag' := congrArg (Nat.mul Q) diag
  change Q*(W+tally L (fun a=>s a*D a))=Q*t2 X at diag'
  rw [Nat.mul_add] at diag'
  have Fr:=Nat.mul_le_mul_left 5 fcap
  rw [Nat.mul_assoc 2 Q,Nat.mul_assoc 5 Q] at sum
  simp only [←Nat.mul_assoc Q Q] at Wbd Bbd
  change Q*tally L (fun a=>s a*D a)≤K*L.length at Wbd
  change Q*t2 B≤K*L.length at Bbd
  change 2*(K*tally L D)+5*F≤2*(Q*W)+7*(K*L.length)
  have align:4*K*tally L D=4*(K*tally L D) := Nat.mul_assoc ..
  rw [align] at sum
  omega

end Hypertree.GraphCount
