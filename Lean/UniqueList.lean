module

public import Completion

@[expose] public section

namespace Hypertree

def uniqueList {α:Type} [DecidableEq α] : List α → List α
  | []=>[]
  | a::l=>let L:=uniqueList l; if a∈L then L else a::L

theorem uniqueList_mem {α:Type} [DecidableEq α] {a:α} {L:List α} :
    a∈uniqueList L ↔ a∈L := by
  induction L generalizing a with
  | nil => simp [uniqueList]
  | cons b L ih =>
    by_cases h : b∈uniqueList L
    · rw [uniqueList,ite_eq_left h,ih]
      have H : b∈L := ih.mp h
      constructor
      · exact List.mem_cons_of_mem _
      · intro m
        obtain rfl|m:=List.mem_cons.mp m
        · exact H
        · exact m
    · rw [uniqueList,ite_eq_right h,List.mem_cons,List.mem_cons,ih]

theorem uniqueList_nodup {α:Type} [DecidableEq α] (L:List α) :
    (uniqueList L).Nodup := by
  induction L with
  | nil => simp [uniqueList]
  | cons a L ih =>
    by_cases t : a∈uniqueList L
    · simpa [uniqueList,t] using ih
    · simpa [uniqueList,t,List.nodup_cons] using ih

theorem uniqueList_length {α:Type} [DecidableEq α] (L:List α) :
    (uniqueList L).length≤L.length := by
  induction L with
  | nil => simp [uniqueList]
  | cons a L ih =>
    by_cases t : a∈uniqueList L <;> simp [uniqueList,t] <;> omega

theorem cycleFree_uniqueList {H:List Triple} (h:CycleFree H) :
    CycleFree (uniqueList H) := cycleFree_of_subset h (fun _ e=>uniqueList_mem.mp e)

theorem wellFormed_uniqueList {H:List Triple} {n:Nat}
    (h:∀ e∈H,e.1<e.2.1 ∧ e.2.1<e.2.2 ∧ e.2.2<n) :
    WellFormed n (uniqueList H) := ⟨uniqueList_nodup H,fun e he=>h e (uniqueList_mem.mp he)⟩

theorem sealed_mono {H K:List Triple} {a b c:Nat} (S:Extends H K)
    (W:∃ x s,Semicycle (canonical a b c::H) x s) :
    ∃ x s,Semicycle (canonical a b c::K) x s := by
  obtain ⟨x,s,t⟩:=W
  refine ⟨x,s,t.1,validWindows_mono t.2.1 ?_,t.2.2⟩
  intro e he
  obtain rfl|he:=List.mem_cons.mp he
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (S _ he)

theorem sealed_excludes {H K:List Triple} {a b c:Nat} (S:Extends H K)
    (free:CycleFree K)
    (W:∃ x s,Semicycle (canonical a b c::H) x s) : canonical a b c∉K := by
  intro B
  obtain ⟨x,s,t⟩:=W
  refine free x s ⟨t.1,validWindows_mono t.2.1 ?_, t.2.2⟩
  intro e he
  obtain rfl|he:=List.mem_cons.mp he
  · exact B
  · exact S _ he

end Hypertree
