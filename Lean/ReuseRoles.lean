module

public import ReuseRolesData

@[expose] public section

namespace Hypertree.Portal.Reuse

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def Ranked : Prop := ∀ i∈List.range totalStates,
  ∀ j∈next[i]!, j<totalStates ∧ ranks[j]!<ranks[i]!

theorem ranked_correct : Ranked := by
  have h : ((List.range totalStates).all fun i =>
      next[i]!.all (fun j=>decide (j<totalStates ∧ ranks[j]!<ranks[i]!)))=true := by decide
  intro i hi j hj
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i hi) j hj)

theorem positive_ranks : ∀ a∈List.range totalStates, 0<ranks[a]! := by
  have h : ((List.range totalStates).all fun a=>decide (0<ranks[a]!))=true := by decide
  exact fun a ha=>of_decide_eq_true (List.all_eq_true.mp h _ ha)

theorem capped_ranks : ∀ a∈List.range totalStates, ranks[a]!≤11 := by
  have h : ((List.range totalStates).all fun a=>decide (ranks[a]!≤11))=true := by decide
  exact fun a ha=>of_decide_eq_true (List.all_eq_true.mp h _ ha)


def AllValid (s:List Nat) : Prop :=
  match s with
  | [] => True
  | [a] => a<totalStates
  | a::b::t => a<totalStates ∧ b∈next[a]! ∧ AllValid (b::t)

def Roles (s:List Nat) : List Nat := s.map (fun i=>families[i]!)

def Danger (s:List Nat) : Prop :=
  firstTags[s.head? |>.getD 0]! = lastTags[s.getLast? |>.getD 0]! →
    3≤s.length → Roles s=[2,3,2] ∨ Roles s=[1,0,0,0,1]

def routes (i:Nat) : Nat→List (List Nat)
  | 0 => [[i]]
  | f+1 => [i] :: ((next[i]!).flatMap (fun j=>(routes j f).map (List.cons i)))

theorem routes_mem {f:Nat} {s:List Nat} {i:Nat}
    (hh:s.head?=some i) (h:AllValid s) (hl:s.length≤f+1) :
    s∈routes i f := by
  induction f generalizing i s with
  | zero =>
    cases s with
    | nil => simp at hh
    | cons a t =>
      cases t with
      | nil =>
        have he : a=i := Option.some.inj hh
        subst i
        simp [routes]
      | cons b t => simp at hl
  | succ f ih =>
    cases s with
    | nil => simp at hh
    | cons a t =>
      have he : a=i := Option.some.inj hh
      subst i
      cases t with
      | nil => simp [routes]
      | cons b t =>
        have hl' : (b::t).length≤f+1 := by simp at hl ⊢; omega
        obtain ⟨_,hb,ht⟩:=h
        exact List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr
          ⟨b,hb,List.mem_map.mpr ⟨b::t,ih rfl ht hl',rfl⟩⟩))

theorem route_len_bound_aux {i:Nat} {t:List Nat} (h:AllValid (i::t)) :
    (i::t).length ≤ ranks[i]! := by
  induction t generalizing i with
  | nil =>
    have hq := positive_ranks
    exact hq i (List.mem_range.mpr h)
  | cons j t ih =>
    obtain ⟨hi,hj,ht⟩:=h
    have hlt := (ranked_correct i (List.mem_range.mpr hi) j hj).2
    have hz := ih ht
    simp only [List.length_cons] at hz ⊢
    omega

theorem route_len_bound {s:List Nat} (h:AllValid s) : s.length≤11 := by
  cases s with
  | nil => simp
  | cons i t =>
    have hq := capped_ranks
    have hi : i<totalStates := by
      cases t with
      | nil => exact h
      | cons j t => exact h.1
    exact Nat.le_trans (route_len_bound_aux h) (hq _ (List.mem_range.mpr hi))

instance (s:List Nat) : Decidable (Danger s) := by
  unfold Danger
  infer_instance

def startChecks (i : Nat) : Bool :=
  (routes i 10).all (fun s=>decide (Danger s))

theorem role_chunk_0 : ([0,1,2,3].all startChecks)=true := by decide
theorem role_chunk_4 : ([4,5,6,7].all startChecks)=true := by decide
theorem role_chunk_8 : ([8,9,10,11].all startChecks)=true := by decide
theorem role_chunk_12 : ([12,13,14,15].all startChecks)=true := by decide
theorem role_chunk_16 : ([16,17,18,19].all startChecks)=true := by decide
theorem role_chunk_20 : ([20,21,22,23].all startChecks)=true := by decide
theorem role_chunk_24 : ([24,25,26,27].all startChecks)=true := by decide
theorem role_chunk_28 : ([28,29,30,31].all startChecks)=true := by decide
theorem role_chunk_32 : ([32,33,34,35].all startChecks)=true := by decide
theorem role_chunk_36 : ([36,37,38,39].all startChecks)=true := by decide
theorem role_chunk_40 : ([40,41,42,43].all startChecks)=true := by decide
theorem role_chunk_44 : ([44,45,46,47].all startChecks)=true := by decide
theorem role_chunk_48 : ([48,49,50,51].all startChecks)=true := by decide
theorem role_chunk_52 : ([52,53,54,55].all startChecks)=true := by decide
theorem role_chunk_56 : ([56,57,58,59].all startChecks)=true := by decide
theorem role_chunk_60 : ([60,61,62,63].all startChecks)=true := by decide
theorem role_chunk_64 : ([64,65,66,67].all startChecks)=true := by decide
theorem role_chunk_68 : ([68,69,70,71].all startChecks)=true := by decide
theorem role_chunk_72 : ([72,73,74,75].all startChecks)=true := by decide
theorem role_chunk_76 : ([76,77,78,79].all startChecks)=true := by decide
theorem role_chunk_80 : ([80,81,82,83].all startChecks)=true := by decide
theorem role_chunk_84 : ([84,85,86,87].all startChecks)=true := by decide
theorem role_chunk_88 : ([88,89,90,91].all startChecks)=true := by decide
theorem role_chunk_92 : ([92,93,94,95].all startChecks)=true := by decide

theorem all_routes_danger : ∀ i∈List.range totalStates, ∀ s∈routes i 10, Danger s := by
  have h : ((List.range totalStates).all startChecks)=true := by
    change ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12,13,14,15] ++ [16,17,18,19] ++ [20,21,22,23] ++ [24,25,26,27] ++ [28,29,30,31] ++ [32,33,34,35] ++ [36,37,38,39] ++ [40,41,42,43] ++ [44,45,46,47] ++ [48,49,50,51] ++ [52,53,54,55] ++ [56,57,58,59] ++ [60,61,62,63] ++ [64,65,66,67] ++ [68,69,70,71] ++ [72,73,74,75] ++ [76,77,78,79] ++ [80,81,82,83] ++ [84,85,86,87] ++ [88,89,90,91] ++ [92,93,94,95]).all startChecks=true
    simp only [List.all_append,role_chunk_0,role_chunk_4,role_chunk_8,role_chunk_12,role_chunk_16,role_chunk_20,role_chunk_24,role_chunk_28,role_chunk_32,role_chunk_36,role_chunk_40,role_chunk_44,role_chunk_48,role_chunk_52,role_chunk_56,role_chunk_60,role_chunk_64,role_chunk_68,role_chunk_72,role_chunk_76,role_chunk_80,role_chunk_84,role_chunk_88,role_chunk_92,Bool.and_self]
  intro i hi s hs
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i hi) s hs)

/-- Only two kinds of legal state trace can both return to their initial
    vertex role and be long enough to be a semicycle. This is role-only;
    the two actual endpoint identities are ruled out geometrically. -/
theorem route_danger {s:List Nat} (h:AllValid s) : Danger s := by
  cases s with
  | nil =>
    intro _ h
    simp at h
  | cons i t =>
    have hi : i<totalStates := by cases t with
      | nil => exact h
      | cons j t => exact h.1
    exact all_routes_danger _ (List.mem_range.mpr hi) _ (routes_mem rfl h (route_len_bound h))

end Hypertree.Portal.Reuse
