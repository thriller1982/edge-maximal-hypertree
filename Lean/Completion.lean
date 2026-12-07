module

public import FreePair

@[expose] public section

namespace Hypertree

def Extends (H K:List Triple) : Prop := ∀ e∈H,e∈K

theorem pair_list_length (L M:List Nat) :
    (L.flatMap (fun x=>M.map (fun y=>(x,y)))).length=L.length*M.length := by
  induction L with
  | nil => simp
  | cons x L ih => simp [ih,Nat.succ_mul,Nat.add_comm]

theorem exists_saturated_extension {H:List Triple} {n:Nat}
    (hw:WellFormed n H) (hc:CycleFree H) :
    ∃ K,SemicycleSaturated n K ∧ Extends H K := by
  classical
  let Good := fun K:List Triple=>WellFormed n K ∧ CycleFree K ∧ Extends H K
  have bound : ∀ K, Good K → K.length≤n*n := by
    intro K hk
    have h1 := cycleFree_size_le_pairs hk.1 hk.2.1
    have h2 := List.length_filter_le (fun p=>shadowBool K p.1 p.2) (pairDomain (List.range n))
    have dom : (pairDomain (List.range n)).length=n*n := by
      unfold pairDomain
      rw [pair_list_length,List.length_range]
    rw [←dom]; exact Nat.le_trans h1 h2
  have find (m:Nat) : (∃ K,Good K ∧ K.length≤m) →
      ∃ K, Good K ∧ K.length≤m ∧ ∀ K', Good K' → K'.length≤m → K'.length≤K.length := by
    induction m with
    | zero => rintro ⟨K,hK,hl⟩; exact ⟨K,hK,hl,by intro K' _ ht; omega⟩
    | succ m ih =>
      intro hh
      by_cases e : ∃ K,Good K ∧ K.length=m+1
      · obtain ⟨K,hK,hL⟩:=e
        exact ⟨K,hK,by omega,by intro K' _ h'; omega⟩
      · obtain ⟨K,hK,hL⟩:=hh
        have neq : K.length≠m+1 := fun h=>e ⟨K,hK,h⟩
        obtain ⟨J,hJ,hL',hmax⟩:=ih ⟨K,hK,by omega⟩
        refine ⟨J,hJ,by omega,?_⟩
        intro K' hk' hl'
        have neq' : K'.length≠m+1 := fun h=>e ⟨K',hk',h⟩
        exact hmax K' hk' (by omega)
  obtain ⟨K,hK,_,hmax⟩ := find (n*n) ⟨H,⟨hw,hc,fun _ h=>h⟩,bound H ⟨hw,hc,fun _ h=>h⟩⟩
  refine ⟨K,⟨hK.1,hK.2.1,?_⟩,hK.2.2⟩
  intro a b c ha hb hl hn
  let J := (a,b,c)::K
  have hJ : WellFormed n J := by
    refine ⟨List.nodup_cons.mpr ⟨hn,hK.1.1⟩,?_⟩
    intro e he
    obtain rfl|he:=List.mem_cons.mp he
    · exact ⟨ha,hb,hl⟩
    · exact hK.1.2 _ he
  by_cases hf : CycleFree J
  · have hGood : Good J := ⟨hJ,hf,fun e he=>List.mem_cons_of_mem _ (hK.2.2 e he)⟩
    have absurd := hmax J hGood (bound J hGood)
    change K.length+1≤K.length at absurd
    omega
  · have hx : ∃ x s, Semicycle J x s := by
      apply Classical.byContradiction
      intro hh
      exact hf (fun x s hs=>hh ⟨x,s,hs⟩)
    obtain ⟨x,s,hs⟩:=hx
    exact ⟨x,s,hs,(semicycle_bounds_automatic hJ hs).1,(semicycle_bounds_automatic hJ hs).2⟩

end Hypertree
