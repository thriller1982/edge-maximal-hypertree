module

public import ReuseRoles

@[expose] public section

namespace Hypertree.Portal.Reuse
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def badArms : List (List Nat) := [[37,62,45],[43,64,39],[49,68,57],[55,70,51]]
def badBackbone : List (List Nat) :=
  [[28,3,4,0,24],[29,5,2,1,26],[34,21,22,18,30],[35,23,20,19,32]]

def PreciseDanger (s:List Nat) : Prop :=
  firstTags[s.head? |>.getD 0]! = lastTags[s.getLast? |>.getD 0]! →
    3≤s.length → s∈badArms ∨ s∈badBackbone

instance (s:List Nat) : Decidable (PreciseDanger s) := by
  unfold PreciseDanger
  infer_instance

def preciseChecks (i : Nat) : Bool :=
  (routes i 10).all (fun s=>decide (PreciseDanger s))

theorem precise_chunk_0 : ([0,1,2,3].all preciseChecks)=true := by decide
theorem precise_chunk_4 : ([4,5,6,7].all preciseChecks)=true := by decide
theorem precise_chunk_8 : ([8,9,10,11].all preciseChecks)=true := by decide
theorem precise_chunk_12 : ([12,13,14,15].all preciseChecks)=true := by decide
theorem precise_chunk_16 : ([16,17,18,19].all preciseChecks)=true := by decide
theorem precise_chunk_20 : ([20,21,22,23].all preciseChecks)=true := by decide
theorem precise_chunk_24 : ([24,25,26,27].all preciseChecks)=true := by decide
theorem precise_chunk_28 : ([28,29,30,31].all preciseChecks)=true := by decide
theorem precise_chunk_32 : ([32,33,34,35].all preciseChecks)=true := by decide
theorem precise_chunk_36 : ([36,37,38,39].all preciseChecks)=true := by decide
theorem precise_chunk_40 : ([40,41,42,43].all preciseChecks)=true := by decide
theorem precise_chunk_44 : ([44,45,46,47].all preciseChecks)=true := by decide
theorem precise_chunk_48 : ([48,49,50,51].all preciseChecks)=true := by decide
theorem precise_chunk_52 : ([52,53,54,55].all preciseChecks)=true := by decide
theorem precise_chunk_56 : ([56,57,58,59].all preciseChecks)=true := by decide
theorem precise_chunk_60 : ([60,61,62,63].all preciseChecks)=true := by decide
theorem precise_chunk_64 : ([64,65,66,67].all preciseChecks)=true := by decide
theorem precise_chunk_68 : ([68,69,70,71].all preciseChecks)=true := by decide
theorem precise_chunk_72 : ([72,73,74,75].all preciseChecks)=true := by decide
theorem precise_chunk_76 : ([76,77,78,79].all preciseChecks)=true := by decide
theorem precise_chunk_80 : ([80,81,82,83].all preciseChecks)=true := by decide
theorem precise_chunk_84 : ([84,85,86,87].all preciseChecks)=true := by decide
theorem precise_chunk_88 : ([88,89,90,91].all preciseChecks)=true := by decide
theorem precise_chunk_92 : ([92,93,94,95].all preciseChecks)=true := by decide

theorem all_routes_precise : ∀ i∈List.range totalStates, ∀ s∈routes i 10, PreciseDanger s := by
  have h : ((List.range totalStates).all preciseChecks)=true := by
    change ([0,1,2,3] ++ [4,5,6,7] ++ [8,9,10,11] ++ [12,13,14,15] ++ [16,17,18,19] ++ [20,21,22,23] ++ [24,25,26,27] ++ [28,29,30,31] ++ [32,33,34,35] ++ [36,37,38,39] ++ [40,41,42,43] ++ [44,45,46,47] ++ [48,49,50,51] ++ [52,53,54,55] ++ [56,57,58,59] ++ [60,61,62,63] ++ [64,65,66,67] ++ [68,69,70,71] ++ [72,73,74,75] ++ [76,77,78,79] ++ [80,81,82,83] ++ [84,85,86,87] ++ [88,89,90,91] ++ [92,93,94,95]).all preciseChecks=true
    simp only [List.all_append,precise_chunk_0,precise_chunk_4,precise_chunk_8,precise_chunk_12,precise_chunk_16,precise_chunk_20,precise_chunk_24,precise_chunk_28,precise_chunk_32,precise_chunk_36,precise_chunk_40,precise_chunk_44,precise_chunk_48,precise_chunk_52,precise_chunk_56,precise_chunk_60,precise_chunk_64,precise_chunk_68,precise_chunk_72,precise_chunk_76,precise_chunk_80,precise_chunk_84,precise_chunk_88,precise_chunk_92,Bool.and_self]
  intro i hi s hs
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h i hi) s hs)

theorem route_precise {s:List Nat} (h:AllValid s) : PreciseDanger s := by
  cases s with
  | nil =>
    intro _ h
    simp at h
  | cons i t =>
    have hi : i<totalStates := by cases t with
      | nil => exact h
      | cons j t => exact h.1
    exact all_routes_precise _ (List.mem_range.mpr hi) _ (routes_mem rfl h (route_len_bound h))

end Hypertree.Portal.Reuse
