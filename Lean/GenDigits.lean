module

public import QuantitativeUpper

@[expose] public section

namespace Hypertree.Portal.APSupply

structure APSet where
  cap : Nat
  digits : List Nat
  pos : 0<digits.length
  bound : ∀ d∈digits, d<cap
  nodup : digits.Nodup
  noAP : ∀ a∈digits,∀ b∈digits,∀ c∈digits,a+b=2*c→a=b ∧ b=c

def deckWidth (X:APSet) := 3*X.cap
def deckSize (X:APSet) := X.digits.length
def expandedDigits (X:APSet) := X.digits.flatMap fun x=>[3*x,3*x+1]

theorem expanded_mem {X:APSet} {d:Nat} : d∈expandedDigits X ↔
    ∃ e∈X.digits,d=3*e ∨ d=3*e+1 := by
  simp [expandedDigits,List.mem_flatMap]

theorem digit_lt {X:APSet} {d:Nat} (h:d∈expandedDigits X) : d<deckWidth X := by
  obtain ⟨a,ha,rfl|rfl⟩ := expanded_mem.mp h <;> have I:=X.bound _ ha <;>
    unfold deckWidth <;> omega

theorem digit_card (X:APSet) : (expandedDigits X).length=2*deckSize X := by
  unfold expandedDigits deckSize
  rw [flatmap_const_length X.digits (fun d=>[3*d,3*d+1]) 2 (fun _ _=>rfl),Nat.mul_comm]

theorem digit_progression {X:APSet} {a b c:Nat} (ha:a∈expandedDigits X)
    (hb:b∈expandedDigits X) (hc:c∈expandedDigits X) (H:a+b=2*c) :
    a=b ∧ b=c := by
  obtain ⟨u,hu,heu⟩:=expanded_mem.mp ha
  obtain ⟨v,hv,hev⟩:=expanded_mem.mp hb
  obtain ⟨w,hw,hew⟩:=expanded_mem.mp hc
  obtain h1|h1:=heu <;> obtain h2|h2:=hev <;> obtain h3|h3:=hew <;>
    rw [h1,h2,h3] at H <;>
    first
    | omega
    | have H' : u+v=2*w := by omega
      obtain ⟨eq1,eq2⟩:=X.noAP u hu v hv w hw H'
      omega

theorem ap_cell_no_cross {X:APSet} {q d e t f:Nat} (hd:d∈expandedDigits X)
    (he:e∈expandedDigits X) (hf:f∈expandedDigits X) (H:d≠e) (hq:d≤q)
    (ht:f≤t) (hz:q-d=t-f) (hw:q+e=t+f) : False := by
  have E:d+e=2*f := by omega
  exact H (digit_progression hd he hf E).1

def cantorParameters (j:Nat) : APSet where
  cap:=3^j
  digits:=ternaryDigits j
  pos:=deck_size_pos j
  bound:=fun _=>Hypertree.Portal.digit_lt
  nodup:=digit_nodup j
  noAP:=fun _ ha _ hb _ hc=>Hypertree.Portal.digit_progression ha hb hc

end Hypertree.Portal.APSupply
