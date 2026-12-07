module

public import GraphCount
public import Nonisolated

@[expose] public section

namespace Hypertree
open GraphCount

noncomputable def nonisoBool (H : List Triple) (a b : Nat) : Bool :=
  @decide (NonIsoShadow H a b) (Classical.propDecidable _)

noncomputable def shadowCompl (H : List Triple) (a b : Nat) : Bool :=
  !(a == b || nonisoBool H a b)

theorem noniso_iff (H : List Triple) (a b : Nat) :
    nonisoBool H a b = true ↔ NonIsoShadow H a b := by
  classical
  unfold nonisoBool
  exact decide_eq_true_iff

theorem noniso_diagonal (H : List Triple) (a : Nat) : nonisoBool H a a = false := by
  have h : ¬ NonIsoShadow H a a := by
    intro h
    obtain ⟨c,f,hc,_⟩ := h
    exact hc.1.1 rfl
  cases hh : nonisoBool H a a
  · rfl
  · exact False.elim (h ((noniso_iff H a a).1 hh))

theorem compl_iff (H : List Triple) (a b : Nat) :
    shadowCompl H a b = true ↔ a≠b ∧ ¬NonIsoShadow H a b := by
  unfold shadowCompl
  simp [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.eq_false_iff, noniso_iff]

theorem shadowCompl_bound {H : List Triple} {n : Nat} (hMax : SemicycleSaturated n H) :
    2*tally (List.range n) (degree (List.range n) (shadowCompl H)) ≤ n*n+2*n := by
  have hh := tally_degree_bound (List.range n) (shadowCompl H) (List.nodup_range (n := n)) (by
    intro u hu v hv huv x hx y hy hux hvx huy hvy
    have ⟨h1,h2⟩ := (compl_iff H u v).1 huv
    have ⟨h3,h4⟩ := (compl_iff H u x).1 hux
    have ⟨h5,h6⟩ := (compl_iff H v x).1 hvx
    have ⟨h7,h8⟩ := (compl_iff H u y).1 huy
    have ⟨h9,h10⟩ := (compl_iff H v y).1 hvy
    exact shadow_complement_unique_triangle hMax (List.mem_range.mp hu) (List.mem_range.mp hv)
      (List.mem_range.mp hx) (List.mem_range.mp hy)
      ⟨⟨h1,h3,h5⟩,h2,h4,h6⟩ ⟨⟨h1,h7,h9⟩,h2,h8,h10⟩)
  simpa using hh

theorem filter_eq_singleton (L : List Nat) (a : Nat) (nd : L.Nodup) (ha : a∈L) :
    L.filter (fun v => a==v) = [a] := by
  induction L with
  | nil => cases ha
  | cons v L ih =>
    obtain ⟨hn,hnd⟩ := List.nodup_cons.mp nd
    obtain rfl | ht := List.mem_cons.mp ha
    · have hf : L.filter (fun w => a==w)=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro w hw hb
        apply hn
        have he : a=w := beq_iff_eq.mp hb
        exact he ▸ hw
      rw [List.filter_cons]; simp only [beq_self_eq_true, ite_true,hf]
    · have hne : a≠v := by
        intro hh
        exact hn (hh ▸ ht)
      have hf : (a==v)=false := by simp [hne]
      simpa [List.filter_cons,hf] using ih hnd ht

theorem row_partition (H : List Triple) (L : List Nat) (nd : L.Nodup)
    (u : Nat) (hu : u∈L) :
    degree L (shadowCompl H) u + degree L (nonisoBool H) u+1=L.length := by
  have hleft := length_partition L (fun v => u==v)
  have hright := length_partition (L.filter fun v => !(u==v)) (nonisoBool H u)
  have h0 : (L.filter fun v => u==v)=[u] := filter_eq_singleton L u nd hu
  have h1 : ((L.filter fun v => !(u==v)).filter (nonisoBool H u))=L.filter (nonisoBool H u) := by
    rw [List.filter_filter]
    congr 1
    funext v
    by_cases h:u=v
    · subst v
      simp [noniso_diagonal]
    · simp [h]
  have h2 : ((L.filter fun v => !(u==v)).filter (fun z => !(nonisoBool H u z))) =
      L.filter (shadowCompl H u) := by
    rw [List.filter_filter]
    congr 1
    funext v
    simp [shadowCompl, Bool.and_comm]
  rw [h0] at hleft
  rw [h1,h2] at hright
  change _ = degree L (nonisoBool H) u + degree L (shadowCompl H) u at hright
  simp at hleft
  omega

theorem tally_ext (L : List Nat) (f g : Nat→Nat)
    (h : ∀ x∈L, f x=g x) : tally L f = tally L g := by
  unfold tally
  congr 1
  exact List.map_congr_left h

theorem tally_add (L : List Nat) (f g : Nat→Nat) :
    tally L (fun x => f x + g x) = tally L f + tally L g := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    simp [tally] at *
    omega

theorem tally_const (L : List Nat) (k : Nat) :
    tally L (fun _ => k) = L.length*k := by
  induction L with
  | nil => simp [tally]
  | cons a l ih =>
    change k+tally l (fun _ => k)=(l.length+1)*k
    rw [ih,Nat.add_mul,Nat.one_mul,Nat.add_comm]

theorem nonisolated_ordered_bound {H : List Triple} {n : Nat} (h : SemicycleSaturated n H) :
    2*tally (List.range n) (degree (List.range n) (nonisoBool H)) + 4*n ≥ n*n := by
  let L:=List.range n
  let g:=degree L (shadowCompl H)
  let f:=degree L (nonisoBool H)
  have hh : tally L (fun x => g x+f x+1)=tally L (fun _=>n) :=
    tally_ext L _ _ (by intro x hx; simpa [L,g,f] using row_partition H L (List.nodup_range (n := n)) x hx)
  rw [tally_add,tally_add,tally_const,tally_const] at hh
  simp only [L,List.length_range,Nat.mul_one] at hh
  change tally L g+tally L f+n=n*n at hh
  have bound := shadowCompl_bound h
  change 2*tally L g ≤ n*n+2*n at bound
  change 2*tally L f+4*n ≥ n*n
  omega

end Hypertree
