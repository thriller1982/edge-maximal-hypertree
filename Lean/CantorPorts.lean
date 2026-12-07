module

public import PortNetwork

@[expose] public section

namespace Hypertree.Portal

def ternaryDigits : Nat → List Nat
  | 0 => [0]
  | j+1 => (ternaryDigits j).flatMap fun x => [3*x,3*x+1]

theorem mem_digits_step {j d:Nat} : d∈ternaryDigits (j+1) ↔
    ∃ x∈ternaryDigits j, d=3*x ∨ d=3*x+1 := by
  simp [ternaryDigits,List.mem_flatMap]

theorem digit_lt {j d:Nat} (h:d∈ternaryDigits j) : d<3^j := by
  induction j generalizing d with
  | zero => simp [ternaryDigits] at h; omega
  | succ j IH =>
    obtain ⟨x,hx,he|he⟩:=mem_digits_step.mp h <;>
      have bound:=IH hx <;> rw [Nat.pow_succ] <;> omega

theorem digit_card (j:Nat) : (ternaryDigits j).length=2^j := by
  induction j with
  | zero => rfl
  | succ j IH =>
    change ((ternaryDigits j).flatMap (fun x => [3*x,3*x+1])).length=_
    have he : ∀ l:List Nat, (l.flatMap (fun x => [3*x,3*x+1])).length=l.length*2 := by
      intro l
      induction l with
      | nil => rfl
      | cons x l il =>
        change (l.flatMap (fun x => [3*x,3*x+1])).length+2=(l.length+1)*2
        rw [il]; omega
    rw [he,IH,Nat.pow_succ]

theorem digit_progression {j a b c:Nat} (ha:a∈ternaryDigits j)
    (hb:b∈ternaryDigits j) (hc:c∈ternaryDigits j) (H:a+b=2*c) :
    a=b ∧ b=c := by
  induction j generalizing a b c with
  | zero => simp [ternaryDigits] at ha hb hc; omega
  | succ j IH =>
    obtain ⟨u,hu,heu⟩:=mem_digits_step.mp ha
    obtain ⟨v,hv,hev⟩:=mem_digits_step.mp hb
    obtain ⟨w,hw,hew⟩:=mem_digits_step.mp hc
    obtain h1|h1:=heu <;> obtain h2|h2:=hev <;> obtain h3|h3:=hew <;>
      rw [h1,h2,h3] at H <;>
      first
      | omega
      | have H' : u+v=2*w := by omega
        obtain ⟨eq1,eq2⟩:=IH hu hv hw H'
        omega

theorem digit_nodup (j:Nat) : (ternaryDigits j).Nodup := by
  induction j with
  | zero => decide
  | succ j old =>
    change ((ternaryDigits j).flatMap (fun x => [3*x,3*x+1])).Nodup
    have h : ∀ l:List Nat, l.Nodup → (l.flatMap (fun x => [3*x,3*x+1])).Nodup := by
      intro l nd
      induction l with
      | nil => simp
      | cons x l il =>
        obtain ⟨hx,hl⟩:=List.nodup_cons.mp nd
        change (3*x::(3*x+1)::(l.flatMap (fun x => [3*x,3*x+1]))).Nodup
        refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,il hl⟩⟩
        · intro hm
          simp only [List.mem_cons,List.mem_flatMap] at hm
          obtain e|⟨y,hy,ey⟩:=hm
          · omega
          · simp at ey
            have : x=y := by omega
            exact hx (this ▸ hy)
        · intro hm
          simp only [List.mem_flatMap] at hm
          obtain ⟨y,hy,ey⟩:=hm
          simp at ey
          have : x=y := by omega
          exact hx (this ▸ hy)
    exact h _ old

theorem cantored_cell_no_cross {j q d e t f:Nat} (hd:d∈ternaryDigits j)
    (he:e∈ternaryDigits j) (hf:f∈ternaryDigits j) (H:d≠e) (hq:d≤q)
    (ht:f≤t) (hz:q-d=t-f) (hw:q+e=t+f) : False := by
  have E:d+e=2*f := by omega
  exact H (digit_progression hd he hf E).1

end Hypertree.Portal
