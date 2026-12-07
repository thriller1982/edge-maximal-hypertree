import Init

namespace Hypertree.GraphCount

def tally (L : List Nat) (f : Nat → Nat) : Nat := (L.map f).sum

def degree (L : List Nat) (g : Nat → Nat → Bool) (v : Nat) : Nat :=
  (L.filter (g v)).length

theorem count_overlap (L : List Nat) (f g : Nat → Bool) :
    (L.filter f).length+(L.filter g).length ≤ L.length+(L.filter (fun x => f x && g x)).length := by
  induction L with
  | nil => simp
  | cons a l ih =>
    cases hf:f a <;> cases hg:g a <;> simp_all [List.filter_cons] <;> omega

theorem unique_filter_bound (L : List Nat) (f : Nat→Bool)
    (nd : L.Nodup) (h : ∀ a∈L, ∀ b∈L, f a = true → f b = true → a=b) :
    (L.filter f).length≤1 := by
  induction L with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp nd
    cases hf : f a
    · simpa [List.filter_cons,hf] using ih hl (fun x hx y hy => h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
    · have hempty : l.filter f=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro b hb hfb
        have hab := h a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb) hf hfb
        exact ha (hab ▸ hb)
      simp [List.filter_cons,hf,hempty]

theorem length_partition (L : List Nat) (g : Nat→Bool) :
    L.length=(L.filter g).length+(L.filter fun z => !(g z)).length := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    cases hg:g a <;> simp [List.filter_cons,hg] at * <;> omega

theorem tally_partition (L : List Nat) (f : Nat→Nat) (g : Nat→Bool) :
    tally L f=tally (L.filter g) f + tally (L.filter fun x => !(g x)) f := by
  induction L with
  | nil => rfl
  | cons a l ih =>
    cases hg:g a <;> simp [tally,List.filter_cons,hg] at * <;> omega

theorem tally_bound (L : List Nat) (f : Nat→Nat) (k : Nat)
    (h : ∀ x∈L, f x ≤ k) : tally L f ≤ L.length*k := by
  induction L with
  | nil => simp [tally]
  | cons a l ih =>
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp [tally,Nat.add_mul] at *
    omega

theorem exists_max_degree (g : Nat→Nat→Bool) :
    ∀ L : List Nat, L ≠ [] → ∃ x∈L, ∀ y∈L, degree L g y≤degree L g x := by
  intro L
  have gen (L' : List Nat) (f : Nat→Nat) :
      L' ≠ [] → ∃ x∈L', ∀ y∈L', f y≤ f x := by
    induction L' with
    | nil => simp
    | cons a l ih =>
      intro _
      by_cases he:l=[]
      · subst l
        refine ⟨a,List.mem_cons_self ..,?_⟩
        simp
      · obtain ⟨b,hb,hmax⟩ := ih he
        by_cases hab:f a≤f b
        · refine ⟨b,List.mem_cons_of_mem _ hb,?_⟩
          intro y hy
          obtain rfl | hyl := List.mem_cons.mp hy
          · exact hab
          · exact hmax y hyl
        · refine ⟨a,List.mem_cons_self ..,?_⟩
          intro y hy
          obtain rfl | hyl := List.mem_cons.mp hy
          · exact Nat.le_refl _
          · exact Nat.le_trans (hmax y hyl) (by omega)
  exact gen L (degree L g)

theorem square_cross (a b : Nat) : 2*(a*b)≤a*a+b*b := by
  by_cases h:a≤b
  · let c:=b-a
    have heq:b=a+c := by omega
    rw [heq]
    simp only [Nat.mul_add,Nat.add_mul]
    have hcomm := Nat.mul_comm c a
    omega
  · let c:=a-b
    have heq:a=b+c := by omega
    rw [heq]
    simp only [Nat.mul_add,Nat.add_mul]
    have hcomm := Nat.mul_comm c b
    omega

theorem tally_degree_bound (L : List Nat) (g : Nat→Nat→Bool) (nd : L.Nodup)
    (one : ∀ u∈L, ∀ v∈L, g u v=true → ∀ x∈L, ∀ y∈L,
      g u x=true → g v x=true → g u y=true → g v y=true → x=y) :
    2*tally L (degree L g) ≤ L.length*L.length+2*L.length := by
  by_cases he:L=[]
  · simp [he,tally]
  obtain ⟨v,hv,hmax⟩ := exists_max_degree g L he
  let n:=L.length
  let D:=degree L g v
  let r:=(L.filter fun z=> !(g v z)).length
  have hn : n=D+r := length_partition L (g v)
  have hj : ∀ u∈L.filter (g v), degree L g u≤ r+1 := by
    intro u hu
    obtain ⟨hul,had⟩ := List.mem_filter.mp hu
    have hu' := unique_filter_bound L (fun x => g v x && g u x) nd (by
      intro a ha b hb ah bh
      have ⟨ha1,ha2⟩ := Bool.and_eq_true_iff.mp ah
      have ⟨hb1,hb2⟩ := Bool.and_eq_true_iff.mp bh
      exact one v hv u hul had a ha b hb ha1 ha2 hb1 hb2)
    have hh := count_overlap L (g v) (g u)
    change D + degree L g u ≤ n + _ at hh
    omega
  have hJ := tally_bound (L.filter (g v)) (degree L g) (r+1) hj
  change _ ≤ D*(r+1) at hJ
  have hK := tally_bound (L.filter fun z => !(g v z)) (degree L g) D (by
    intro u hu
    exact hmax u (List.mem_filter.mp hu).1)
  change _ ≤ r*D at hK
  have hp := tally_partition L (degree L g) (g v)
  have hD : D≤n := by omega
  have hD0 : 2*(D*r) ≤ D*D+r*r := square_cross D r
  have hn2 : n*n=D*D+(D*r+r*D)+r*r := by
    rw [hn]
    simp only [Nat.mul_add, Nat.add_mul]
    omega
  have hcomm := Nat.mul_comm r D
  simp only [Nat.mul_add,Nat.mul_one] at hJ
  change 2*tally L (degree L g) ≤ n*n+2*n
  omega

end Hypertree.GraphCount
