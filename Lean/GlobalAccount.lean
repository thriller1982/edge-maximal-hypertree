module

public import LocalAccount

@[expose] public section

namespace Hypertree
open GraphCount

theorem shad_comp_exclusive {H U : List Triple} {z : Triple} {a b:Nat}
    (hu : ∀ e∈U, e∈H) (hnot : ∀ e∈U, e∉comp H z)
    (hc:Shadow (comp H z) a b) : ¬Shadow U a b := by
  intro hh
  obtain ⟨c,hc⟩ := hc
  obtain ⟨d,hd⟩ := hh
  have r:=mem_comp.mp hc.2
  have r' := shared_reach (show Has H a b c from ⟨hc.1,reach_end r⟩) (has_sub hd hu)
  exact hnot _ hd.2 (mem_comp.mpr (reach_trans r r'))

theorem account_partition {H U C V:List Triple} (L:List Nat) (s:Nat→Nat) (Q:Nat)
    (he : ∀ e, e∈U ↔ e∈C∨e∈V)
    (hd : ∀ a b, Shadow C a b → ¬Shadow V a b) :
    account H U L s Q=account H C L s Q+account H V L s Q := by
  unfold account pairSupport
  rw [←psum_select,←psum_select,←psum_select,←psum_add]
  apply psum_ext
  intro p _
  obtain ⟨a,b⟩ := p
  have hs : Shadow U a b ↔ Shadow C a b ∨ Shadow V a b := by
    constructor
    · rintro ⟨c,hc⟩
      obtain h | h := (he _).1 hc.2
      · exact Or.inl ⟨c,hc.1,h⟩
      · exact Or.inr ⟨c,hc.1,h⟩
    · rintro (⟨c,hc⟩ | ⟨c,hc⟩)
      · exact ⟨c,hc.1,(he _).2 (Or.inl hc.2)⟩
      · exact ⟨c,hc.1,(he _).2 (Or.inr hc.2)⟩
  by_cases hc:Shadow C a b
  · have hn := hd a b hc
    have hbu := (shadowBool_iff U a b).2 (hs.2 (Or.inl hc))
    have hbc := (shadowBool_iff C a b).2 hc
    have hbv : shadowBool V a b=false := by
      cases hh:shadowBool V a b
      · rfl
      · exact False.elim (hn ((shadowBool_iff V a b).1 hh))
    simp [hbu,hbc,hbv]
  · have hbc : shadowBool C a b=false := by
      cases hh:shadowBool C a b
      · rfl
      · exact False.elim (hc ((shadowBool_iff C a b).1 hh))
    have heq : shadowBool U a b=shadowBool V a b := by
      cases hbu:shadowBool U a b <;> cases hbv:shadowBool V a b <;> try rfl
      · have h := (shadowBool_iff U a b).2 (hs.2 (Or.inr ((shadowBool_iff V a b).1 hbv)))
        rw [hbu] at h
        cases h
      · have h := (hs.1 ((shadowBool_iff U a b).1 hbu)).resolve_left hc
        have h' := (shadowBool_iff V a b).2 h
        rw [hbv] at h'
        cases h'
    simp [hbc,heq]

theorem total_account {H:List Triple} {n d Q:Nat} {s:Nat→Nat}
    (hMax:SemicycleSaturated n H) (hd:24≤d)
    (hH : let L:=List.range n; let g:=fullCompl H; ∀ a∈L, high L g d a=true → s a*degree L g a=Q)
    (hL : let L:=List.range n; let g:=fullCompl H; ∀ a∈L, high L g d a=false → s a=0) :
    d*account H H (List.range n) s Q ≤ 20*((d*Q)*H.length)+40*(Q*H.length) := by
  classical
  let L:=List.range n
  let const:=20*(d*Q)+40*Q
  have all (fuel:Nat) : ∀ U:List Triple,
      U.length≤fuel → U.Nodup → (∀ e∈U,e∈H) →
      (∀ e∈U, ∀ f, TightReach H e f → f∈U) →
      d*account H U L s Q≤const*U.length := by
    induction fuel with
    | zero =>
      intro U hf _ _ _
      have hu : U=[] := by cases U <;> simp_all
      subst U
      have hp : pairSupport L []=[] := by
        unfold pairSupport
        apply List.filter_eq_nil_iff.mpr
        intro p _ hh
        obtain ⟨k,hk⟩ := (shadowBool_iff [] p.1 p.2).1 hh
        cases hk.2
      simp [account,hp,psum]
    | succ f ih =>
      intro U hf nd sub clo
      by_cases he:U=[]
      · exact ih U (by simp [he]) nd sub clo
      let zr:=U.head he
      have hzr : zr∈U := List.head_mem he
      have hzH := sub _ hzr
      let C:=comp H zr
      let g:=fun e=> decide (e∈C)
      let V:=U.filter (fun e=> !(g e))
      have hg : ∀ e, g e=true ↔ e∈C := by intro e; unfold g; exact decide_eq_true_iff
      have hn : ∀ e, g e=false ↔ e∉C := by intro e; rw [Bool.eq_false_iff]; exact not_congr (hg e)
      have csub : ∀ e∈C,e∈U := fun e he=>clo _ hzr e (mem_comp.mp he)
      have hv : ∀ e, e∈V ↔ e∈U ∧ e∉C := by simp [V,List.mem_filter,hn]
      have hsplit : ∀ e, e∈U ↔ e∈C∨e∈V := by
        intro e
        rw [hv]
        constructor
        · intro he
          by_cases h:e∈C
          · exact Or.inl h
          · exact Or.inr ⟨he,h⟩
        · rintro (h|⟨h,_⟩)
          · exact csub _ h
          · exact h
      have hclos : ∀ e∈V, ∀ w, TightReach H e w→w∈V := by
        intro a ha b hr
        obtain ⟨ha1,ha2⟩ := (hv a).1 ha
        exact (hv b).2 ⟨clo _ ha1 _ hr,fun hb=>ha2 (comp_closed hb (reach_symm hr))⟩
      have hr : U.length=C.length+V.length := by
        have hpl (K:List Triple) :
            K.length = (K.filter g).length+(K.filter fun e=> !(g e)).length := by
          induction K with
          | nil => rfl
          | cons a l ih =>
            cases h:g a <;> simp [List.filter_cons,h] at * <;> omega
        have heq : ∀ e, e∈U.filter g ↔ e∈C := by
          intro e
          rw [List.mem_filter,hg]
          exact ⟨And.right,fun he=>⟨csub _ he,he⟩⟩
        have h1 := length_le_mem (U.filter g) C (nd.filter _) (fun a ha=>(heq a).1 ha)
        have h2 := length_le_mem C (U.filter g) (hMax.1.1.filter _) (fun a ha=>(heq a).2 ha)
        have hpl' := hpl U
        change U.length=(U.filter g).length+V.length at hpl'
        omega
      have hCpos : 0<C.length := List.length_pos_of_mem (mem_comp.mpr (.refl _ hzH))
      have hV : V.length≤f := by omega
      have hndV : V.Nodup := nd.filter _
      have hsubV : ∀ a∈V,a∈H := fun a ha=>sub a ((hv a).1 ha).1
      have hi := ih V hV hndV hsubV hclos
      have hl := local_account hMax hzH hd hH hL
      change d*account H C L s Q≤20*((d*Q)*C.length)+40*(Q*C.length) at hl
      have hq : const*C.length=20*((d*Q)*C.length)+40*(Q*C.length) := by
        simp only [const,Nat.add_mul,Nat.mul_assoc]
      rw [←hq] at hl
      have haa := account_partition (H:=H) L s Q hsplit (fun a b hc =>
        shad_comp_exclusive hsubV (fun a ha=>((hv a).1 ha).2) hc)
      rw [haa,Nat.mul_add,hr,Nat.mul_add]
      omega
  have h := all H.length H (by omega) hMax.1.1 (fun _ h=>h) (fun _ _ _ hr=>reach_end hr)
  simp only [const,Nat.add_mul,Nat.mul_assoc] at h
  simpa only [Nat.mul_assoc] using h

end Hypertree
