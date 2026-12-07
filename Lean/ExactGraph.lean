module

public import ComponentSize

@[expose] public section

namespace Hypertree.GraphCount
open Hypertree

def OneCommon (L:List Nat) (g:Nat→Nat→Bool) : Prop :=
  ∀ u∈L, ∀ v∈L, g u v=true → ∀ x∈L, ∀ y∈L,
    g u x=true → g v x=true → g u y=true → g v y=true → x=y

def Tri (L:List Nat) (g:Nat→Nat→Bool) : Prop :=
  ∃ a∈L, ∃ b∈L, ∃ c∈L, g a b=true ∧ g a c=true ∧ g b c=true

theorem no_triangle_bound (L:List Nat) (g:Nat→Nat→Bool)
    (no:¬Tri L g) :
    2*tally L (degree L g) ≤ L.length*L.length := by
  by_cases he:L=[]
  · simp [he,tally]
  obtain ⟨v,hv,hmax⟩ := exists_max_degree g L he
  let D:=degree L g v
  let r:=(L.filter fun x=> !(g v x)).length
  have hlen : L.length=D+r := length_partition L (g v)
  have ha : ∀ u∈L.filter (g v), degree L g u≤r := by
    intro u hu
    obtain ⟨hul,had⟩ := List.mem_filter.mp hu
    have hn : L.filter (fun x=>g v x && g u x)=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx hh
      obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hh
      exact no ⟨v,hv,u,hul,x,hx,had,h1,h2⟩
    have hc := count_overlap L (g v) (g u)
    rw [hn,List.length_nil,Nat.add_zero] at hc
    change D + degree L g u≤L.length at hc
    omega
  have hJ := tally_bound (L.filter (g v)) (degree L g) r ha
  change _ ≤ D*r at hJ
  have hK := tally_bound (L.filter (fun x=> !(g v x))) (degree L g) D
    (fun x hx=>hmax x (List.mem_filter.mp hx).1)
  change _ ≤ r*D at hK
  have hp:=tally_partition L (degree L g) (g v)
  have hc := square_cross D r
  have hcomm := Nat.mul_comm D r
  rw [hlen,Nat.add_mul,Nat.mul_add,Nat.mul_add]
  omega

theorem no_loop_degree (L:List Nat) (g:Nat→Nat→Bool) (x:Nat)
    (hx:x∈L) (no:g x x=false) : degree L g x≤L.length-1 := by
  have h := length_partition L (g x)
  have hx' : x∈L.filter (fun y=> !(g x y)) := List.mem_filter.mpr ⟨hx,by simp [no]⟩
  have hs:=List.length_pos_of_mem hx'
  change L.length=degree L g x+(L.filter (fun y=> !(g x y))).length at h
  omega

theorem generic_degree_cap (L:List Nat) (g:Nat→Nat→Bool) (ir:∀ a,g a a=false) :
    tally L (degree L g)≤L.length*(L.length-1) :=
  tally_bound _ _ _ (fun a ha=>no_loop_degree L g a ha (ir a))

theorem partition_degrees (L:List Nat) (g:Nat→Nat→Bool) (p:Nat→Bool)
    (symm:∀ a b,g a b=g b a) :
    let A:=L.filter p
    let B:=L.filter (fun x=> !(p x))
    tally L (degree L g) = tally A (degree A g)+tally B (degree B g)+2*tally B (degree A g) := by
  intro A B
  let f:=fun a b=>if g a b then 1 else 0
  have he : ∀ a, degree L g a = degree A g a+degree B g a := by
    intro a
    rw [degree_tally,degree_tally,degree_tally]
    exact tally_partition L (f a) p
  have h0 := tally_ext L (degree L g) _ (fun a _=>he a)
  rw [tally_add,tally_partition L (degree A g) p,tally_partition L (degree B g) p] at h0
  have hswap : tally A (degree B g)=tally B (degree A g) := by
    have h1 := tally_ext A (degree B g) _ (fun a _=>degree_tally B g a)
    have h2 := tally_ext B (degree A g) _ (fun a _=>degree_tally A g a)
    rw [h1,h2,tally_swap]
    apply tally_ext
    intro b _
    apply tally_ext
    intro a _
    change (if g a b then 1 else 0)=(if g b a then 1 else 0)
    rw [symm]
  change _=tally A (degree A g)+tally B (degree A g)+(tally A (degree B g)+tally B (degree B g)) at h0
  rw [hswap] at h0
  omega

theorem triangle_remove_charge (L:List Nat) (g:Nat→Nat→Bool)
    (nd:L.Nodup) (symm:∀ a b,g a b=g b a) (ir:∀ a,g a a=false)
    (one:OneCommon L g) (tri:Tri L g) :
    ∃ B:List Nat, B.Nodup ∧ (∀ x∈B,x∈L) ∧ B.length+3=L.length ∧
      tally L (degree L g)≤tally B (degree B g)+2*L.length := by
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩:=tri
  have hxy' : x≠y := by
    intro h
    subst y
    rw [ir] at hxy
    cases hxy
  have hxz' : x≠z := by
    intro h
    subst z
    rw [ir] at hxz
    cases hxz
  have hyz' : y≠z := by
    intro h
    subst z
    rw [ir] at hyz
    cases hyz
  let p:=fun a=>a==x||a==y||a==z
  let A:=L.filter p
  let B:=L.filter fun a=> !(p a)
  have hA : ∀ a, a∈A ↔ a∈[x,y,z] := by
    intro a
    simp only [A,List.mem_filter,p,Bool.or_eq_true,beq_iff_eq,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · exact fun h=>h.2.elim (fun h=>h.elim Or.inl (fun h=>Or.inr (Or.inl h))) (fun h=>Or.inr (Or.inr h))
    · rintro (rfl | rfl | rfl)
      · exact ⟨hx,Or.inl (Or.inl rfl)⟩
      · exact ⟨hy,Or.inl (Or.inr rfl)⟩
      · exact ⟨hz,Or.inr rfl⟩
  have Ah:A.length=3 := by
    have h1 := length_le_mem A [x,y,z] (nd.filter _) (fun a ha=>(hA a).1 ha)
    have h2 := length_le_mem [x,y,z] A (by simp [List.nodup_cons,hxy',hxz',hyz']) (fun a ha=>(hA a).2 ha)
    simp at h1 h2
    omega
  have hpart := length_partition L p
  change L.length=A.length+B.length at hpart
  rw [Ah] at hpart
  have hout (a:Nat) (ha:a∈B) : a∉A := by
    have hg := List.mem_filter.mp ha |>.2
    intro ha'
    have hr := List.mem_filter.mp ha' |>.2
    simp [hr] at hg
  have hcross : ∀ a∈B, degree A g a ≤1 := by
    intro a ha
    apply unique_filter_bound A (g a) (nd.filter _)
    intro u hu v hv hagu hagv
    have hna:=hout a ha
    have hn (j:Nat) (hj:j∈[x,y,z]) : a≠j := by
      intro he
      apply hna
      exact (hA a).2 (he.symm ▸ hj)
    have hc (u v w:Nat) (hu:u∈L) (hv:v∈L) (hw:w∈L) (huv:g u v=true)
        (huw:g u w=true) (hvw:g v w=true) (hau:g a u=true) (hav:g a v=true)
        (hw':w∈[x,y,z]) : False := by
      have h1 : g u a=true := (symm u a).trans hau
      have h2 : g v a=true := (symm v a).trans hav
      have h:=one u hu v hv huv a (List.mem_filter.mp ha).1 w hw h1 h2 huw hvw
      exact (hn w hw') h
    have hyx := (symm y x).trans hxy
    have hzx := (symm z x).trans hxz
    have hzy := (symm z y).trans hyz
    have h1 := (hA u).1 hu
    have h2 := (hA v).1 hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h1 h2
    obtain h1 | h1 | h1 := h1 <;> obtain h2 | h2 | h2 := h2 <;> subst u <;> subst v <;> try rfl
    · exact False.elim (hc x y z hx hy hz hxy hxz hyz hagu hagv (by simp))
    · exact False.elim (hc x z y hx hz hy hxz hxy hzy hagu hagv (by simp))
    · exact False.elim (hc y x z hy hx hz hyx hyz hxz hagu hagv (by simp))
    · exact False.elim (hc y z x hy hz hx hyz hyx hzx hagu hagv (by simp))
    · exact False.elim (hc z x y hz hx hy hzx hzy hxy hagu hagv (by simp))
    · exact False.elim (hc z y x hz hy hx hzy hzx hyx hagu hagv (by simp))
  have hc := tally_bound B (degree A g) 1 hcross
  have hAdeg := generic_degree_cap A g ir
  rw [Ah] at hAdeg
  have hdegree := partition_degrees L g p symm
  change tally L (degree L g)=tally A (degree A g)+tally B (degree B g)+2*tally B (degree A g) at hdegree
  refine ⟨B,nd.filter _,fun a ha=>(List.mem_filter.mp ha).1,by omega,?_⟩
  omega

theorem exact_degree_bound (L:List Nat) (g:Nat→Nat→Bool)
    (nd:L.Nodup) (symm:∀ a b,g a b=g b a) (ir:∀ a,g a a=false) (one:OneCommon L g)
    (hL:4≤L.length) :
    2*tally L (degree L g) ≤ L.length*L.length := by
  classical
  let P := fun k=>∀ L:List Nat, L.length≤k → L.Nodup → OneCommon L g →
    4≤L.length → 2*tally L (degree L g)≤L.length*L.length
  have main : ∀ k,P k := by
    intro k
    induction k with
    | zero => intro L h _ _ hL; omega
    | succ k ih =>
      intro L hh nd one hL
      by_cases he:Tri L g
      · obtain ⟨B,hnd,hsub,hlen,hcount⟩:=triangle_remove_charge L g nd symm ir one he
        by_cases hB:4≤B.length
        · have hBound := ih B (by omega) hnd (by
            intro u hu v hv hg x hx y hy
            exact one u (hsub _ hu) v (hsub _ hv) hg x (hsub _ hx) y (hsub _ hy)) hB
          rw [←hlen,Nat.add_mul,Nat.mul_add,Nat.mul_add]
          have h1:=Nat.mul_comm B.length 3
          omega
        · have hBound := generic_degree_cap B g ir
          have hcase:B.length=1∨B.length=2∨B.length=3 := by omega
          obtain h|h|h:=hcase <;> rw [h] at hlen hBound <;> (have hp:L.length= _ := hlen.symm; rw [hp]; omega)
      · exact no_triangle_bound L g he
  exact main L.length L (by omega) nd one hL

end Hypertree.GraphCount


namespace Hypertree
open GraphCount

theorem shadowCompl_symm (H:List Triple) (a b:Nat) :
    shadowCompl H a b=shadowCompl H b a := by
  cases h1:shadowCompl H a b <;> cases h2:shadowCompl H b a <;> try rfl
  · obtain ⟨hne,hno⟩ := (compl_iff H b a).1 h2
    have hh := (compl_iff H a b).2 ⟨Ne.symm hne,no_noniso_swap hno⟩
    rw [h1] at hh
    cases hh
  · obtain ⟨hne,hno⟩ := (compl_iff H a b).1 h1
    have hh := (compl_iff H b a).2 ⟨Ne.symm hne,no_noniso_swap hno⟩
    rw [h2] at hh
    cases hh

theorem shadowCompl_exact {H:List Triple} {n:Nat} (hMax:SemicycleSaturated n H) (hn:4≤n) :
    2*tally (List.range n) (degree (List.range n) (shadowCompl H))≤n*n := by
  have h1 (a:Nat) : shadowCompl H a a=false := by simp [shadowCompl]
  have h2 : OneCommon (List.range n) (shadowCompl H) := by
    intro u hu v hv huv x hx y hy hux hvx huy hvy
    have ⟨h1,h2⟩ := (compl_iff H u v).1 huv
    have ⟨h3,h4⟩ := (compl_iff H u x).1 hux
    have ⟨h5,h6⟩ := (compl_iff H v x).1 hvx
    have ⟨h7,h8⟩ := (compl_iff H u y).1 huy
    have ⟨h9,h10⟩ := (compl_iff H v y).1 hvy
    exact shadow_complement_unique_triangle hMax (List.mem_range.mp hu) (List.mem_range.mp hv)
      (List.mem_range.mp hx) (List.mem_range.mp hy)
      ⟨⟨h1,h3,h5⟩,h2,h4,h6⟩ ⟨⟨h1,h7,h9⟩,h2,h8,h10⟩
  have h := exact_degree_bound (List.range n) (shadowCompl H)
    (List.nodup_range (n := n)) (shadowCompl_symm H) h1 h2 (by simpa using hn)
  simpa using h

theorem nonisolated_ordered_sharp {H:List Triple} {n:Nat}
    (h:SemicycleSaturated n H) (hn:4≤n) :
    2*tally (List.range n) (degree (List.range n) (nonisoBool H))+2*n≥n*n := by
  let L:=List.range n
  let g:=degree L (shadowCompl H)
  let f:=degree L (nonisoBool H)
  have hh : tally L (fun x=>g x+f x+1)=tally L (fun _=>n) :=
    tally_ext L _ _ (by intro x hx; simpa [L,g,f] using row_partition H L (List.nodup_range (n := n)) x hx)
  rw [tally_add,tally_add,tally_const,tally_const] at hh
  simp only [L,List.length_range,Nat.mul_one] at hh
  change tally L g+tally L f+n=n*n at hh
  have bound:=shadowCompl_exact h hn
  change 2*tally L g≤n*n at bound
  change 2*tally L f+2*n≥n*n
  omega

end Hypertree
