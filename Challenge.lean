module

public import Init

@[expose] public section

/-!
# Minimum size of edge-maximal 3-uniform hypertrees

The vertices are the natural numbers below n. Each edge is a sorted triple
of distinct vertices, and an edge list has no repetitions. A trail uses
distinct consecutive triple windows. A semicycle is a trail whose endpoints
coincide. A hypertree is semicycle-free and chain-connected. Edge-maximality
requires every missing triple to create a semicycle when it is added.

The minimum edge count is n²/8 + o(n²), expressed below via reciprocal
tolerances. The finite inequalities give a lower bound and an end-to-end
upper construction. Stability controls the imbalance, the distance of the
shadow complement from a complete bipartite graph, and the number of
edges meeting both parts.
-/

namespace Hypertree

abbrev Triple := Nat × Nat × Nat

def canonical (a b c : Nat) : Triple :=
  let lo := min a (min b c)
  let hi := max a (max b c)
  (lo, a + b + c - lo - hi, hi)

def Distinct (a b c : Nat) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c

def Has (H : List Triple) (a b c : Nat) : Prop :=
  Distinct a b c ∧ canonical a b c ∈ H

def windows : List Nat → List Triple
  | a :: b :: c :: t => canonical a b c :: windows (b :: c :: t)
  | _ => []

def validWindows (H : List Triple) : List Nat → Prop
  | a :: b :: c :: t => Has H a b c ∧ validWindows H (b :: c :: t)
  | _ => True

def Trail (H : List Triple) (s : List Nat) : Prop :=
  s.length ≥ 3 ∧ validWindows H s ∧ (windows s).Nodup

def Semicycle (H : List Triple) (a : Nat) (s : List Nat) : Prop :=
  Trail H (a :: (s ++ [a]))

def CycleFree (H : List Triple) : Prop := ∀ a s, ¬ Semicycle H a s

def ChainConnected (n : Nat) (H : List Triple) : Prop :=
  ∀ a b, a < n → b < n → a ≠ b →
    ∃ s, Trail H s ∧ s.head? ≠ s.getLast? ∧ a ∈ s ∧ b ∈ s ∧ ∀ v ∈ s, v < n

def WellFormed (n : Nat) (H : List Triple) : Prop :=
  H.Nodup ∧ ∀ e ∈ H, e.1 < e.2.1 ∧ e.2.1 < e.2.2 ∧ e.2.2 < n

def EdgeMaximal (n : Nat) (H : List Triple) : Prop :=
  WellFormed n H ∧ ChainConnected n H ∧ CycleFree H ∧
    ∀ a b c, a < b → b < c → c < n → (a,b,c) ∉ H →
      ∃ x s, Semicycle ((a,b,c) :: H) x s ∧ x < n ∧ ∀ v ∈ s, v < n

def SemicycleSaturated (n : Nat) (H : List Triple) : Prop :=
  WellFormed n H ∧ CycleFree H ∧
    ∀ a b c, a < b → b < c → c < n → (a,b,c) ∉ H →
      ∃ x s, Semicycle ((a,b,c) :: H) x s ∧ x < n ∧ ∀ v ∈ s, v < n

def Shadow (H : List Triple) (a b : Nat) : Prop := ∃ c, Has H a b c

def AttainsMinimum (n:Nat) (H:List Triple) : Prop :=
  EdgeMaximal n H ∧ ∀ J, EdgeMaximal n J → H.length≤J.length

namespace GraphCount

def tally (L : List Nat) (f : Nat → Nat) : Nat := (L.map f).sum

def degree (L : List Nat) (g : Nat → Nat → Bool) (v : Nat) : Nat :=
  (L.filter (g v)).length

def partA (L:List Nat) (p:Nat→Bool) := L.filter p

def partB (L:List Nat) (p:Nat→Bool) := L.filter fun x=>!(p x)

def orderedInside (L:List Nat) (g:Nat→Nat→Bool) := tally L (degree L g)

def crossPresent (L:List Nat) (p:Nat→Bool) (g:Nat→Nat→Bool) :=
    tally (partB L p) (degree (partA L p) g)

def crossAbsent (L:List Nat) (p:Nat→Bool) (g:Nat→Nat→Bool) :=
    (partA L p).length*(partB L p).length-crossPresent L p g

def bipartiteDistance (L:List Nat) (p:Nat→Bool) (g:Nat→Nat→Bool) :=
  orderedInside (partA L p) g+orderedInside (partB L p) g+
    2*crossAbsent L p g

def imbalance (L:List Nat) (p:Nat→Bool) :=
  ((partA L p).length-(partB L p).length)+((partB L p).length-(partA L p).length)

end GraphCount

noncomputable def shadowBool (H : List Triple) (a b : Nat) : Bool :=
  @decide (Shadow H a b) (Classical.propDecidable _)

noncomputable def fullCompl (H : List Triple) (a b : Nat) : Bool :=
  !(a==b || shadowBool H a b)

def mixedFlag (p:Nat→Bool) (e:Triple) :=
    (p e.1 != p e.2.1) || (p e.1 != p e.2.2)

def mixedEdges (p:Nat→Bool) (H:List Triple) := H.filter (mixedFlag p)

end Hypertree

namespace Hypertree
open GraphCount

theorem sharp_asymptotic (C:Nat) :
    ∃ threshold, ∀ n≥threshold, ∃ H, AttainsMinimum n H ∧
      C*(n*n)≤8*C*H.length+n*n ∧ 8*C*H.length≤(C+1)*(n*n) := by
  sorry

theorem conjecture10_false (L:Nat) :
    ∃ threshold, ∀ n≥threshold, ∃ H, EdgeMaximal n H ∧
      4*H.length+4*L*n<n*(n-1) := by
  sorry

theorem saturated_lower_15 {H:List Triple} {n:Nat} (h:SemicycleSaturated n H) :
    5*(n*n)≤40*H.length+15*n := by
  sorry

theorem saturated_edge_stability {H:List Triple} {n:Nat} (h:SemicycleSaturated n H)
    (hn:4≤n) :
    ∃ p:Nat→Bool,
      let E:=40*H.length+15*n-5*(n*n)
      let L:=List.range n
      3*(imbalance L p*imbalance L p)≤E+6*n ∧
      6*bipartiteDistance L p (fullCompl H)≤21*E+168*n ∧
      (mixedEdges p H).length≤500*(E+n) := by
  sorry

namespace Portal.Reuse

theorem diagonal_power_upper (n:Nat) (H:2601<n) :
    ∃ H,EdgeMaximal n H ∧ (8*H.length-n*n)^2≤16000000^2*n^3 := by
  sorry

end Portal.Reuse
end Hypertree
