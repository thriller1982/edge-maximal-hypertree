module

public import MixedGlobal

@[expose] public section

namespace Hypertree
open GraphCount

def poorDegree (L:List Nat) (g:Nat→Nat→Bool) (a:Nat) :=
    decide (8*degree L g a<L.length)

theorem missing_degree_row {L:List Nat} {g:Nat→Nat→Bool} {p:Nat→Bool}
    (BA:L.length≤4*(partA L p).length) (BB:L.length≤4*(partB L p).length)
    {a:Nat} (H:poorDegree L g a=true) :
    L.length≤8*degree L (Mismatch p g) a := by
  have E : 8*degree L g a<L.length := of_decide_eq_true H
  have g0 := adj_degree_split L p g a
  have g1 := adj_degree_split L p (Mismatch p g) a
  cases C:p a
  · have Eq : degree (partA L p) (Mismatch p g) a =
        degree (partA L p) (fun u v=> !(g u v)) a := by
      apply degree_ext_row
      intro b hb
      have u:p b=true := (List.mem_filter.mp hb).2
      simp [Mismatch,Bicolor,C,u]
    have sum:=length_partition (partA L p) (g a)
    change (partA L p).length=degree (partA L p) g a+
      degree (partA L p) (fun u v=> !(g u v)) a at sum
    rw [←Eq] at sum
    omega
  · have Eq : degree (partB L p) (Mismatch p g) a =
        degree (partB L p) (fun u v=> !(g u v)) a := by
      apply degree_ext_row
      intro b hb
      have u:(!(p b))=true := (List.mem_filter.mp hb).2
      have u':p b=false := by simpa using u
      simp [Mismatch,Bicolor,C,u']
    have sum:=length_partition (partB L p) (g a)
    change (partB L p).length=degree (partB L p) g a+
      degree (partB L p) (fun u v=> !(g u v)) a at sum
    rw [←Eq] at sum
    omega

theorem poor_degree_count {L:List Nat} {g:Nat→Nat→Bool} {p:Nat→Bool}
    (sym:∀ a b,g a b=g b a)
    (BA:L.length≤4*(partA L p).length) (BB:L.length≤4*(partB L p).length) :
    L.length*(L.filter (poorDegree L g)).length≤8*bipartiteDistance L p g := by
  have B := tally_mono L (fun a=>if poorDegree L g a then L.length else 0)
    (fun a=>8*degree L (Mismatch p g) a) (by
      intro a _
      cases h:poorDegree L g a
      · simp [h]
      · simpa [h] using missing_degree_row BA BB h)
  rw [tally_select,tally_const,tally_mul] at B
  rw [Nat.mul_comm (List.filter (poorDegree L g) L).length L.length] at B
  change L.length*(L.filter (poorDegree L g)).length≤8*orderedInside L (Mismatch p g) at B
  rwa [discrepancy_count L p g sym] at B

theorem bicolor_total (L:List Nat) (p:Nat→Bool) :
    orderedInside L (Bicolor p)=2*((partA L p).length*(partB L p).length) := by
  let A:=partA L p
  let B:=partB L p
  have sym : ∀ a b,Bicolor p a b=Bicolor p b a := by
    intro a b
    unfold Bicolor
    cases p a <;> cases p b <;> simp
  have ha:∀ a∈A,p a=true := fun _ h=>(List.mem_filter.mp h).2
  have hb:∀ a∈B,p a=false := fun a h=>by have T:(!(p a))=true:=(List.mem_filter.mp h).2; simpa using T
  have P0:orderedInside A (Bicolor p)=0 := by
    have H:=tally_ext A (degree A (Bicolor p)) (fun _=>0) (by
      intro a aH
      unfold degree
      have E : A.filter (Bicolor p a)=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx e
        simp [Bicolor,ha a aH,ha x hx] at e
      rw [E]
      rfl)
    simp [orderedInside,H,tally_const]
  have P1:orderedInside B (Bicolor p)=0 := by
    have H:=tally_ext B (degree B (Bicolor p)) (fun _=>0) (by
      intro a aH
      unfold degree
      have E : B.filter (Bicolor p a)=[] := by
        apply List.filter_eq_nil_iff.mpr
        intro x hx e
        simp [Bicolor,hb a aH,hb x hx] at e
      rw [E]
      rfl)
    simp [orderedInside,H,tally_const]
  have P2:crossPresent L p (Bicolor p)=A.length*B.length := by
    have H:=tally_ext B (degree A (Bicolor p)) (fun _=>A.length) (by
      intro a aH
      unfold degree
      have E : A.filter (Bicolor p a)=A := by
        apply List.filter_eq_self.mpr
        intro x hx
        simp [Bicolor,hb a aH,ha x hx]
      rw [E])
    simpa [crossPresent,A,B,tally_const,Nat.mul_comm] using H
  have P:=partition_degrees L (Bicolor p) p sym
  change orderedInside L (Bicolor p)=orderedInside A (Bicolor p)+
    orderedInside B (Bicolor p)+2*crossPresent L p (Bicolor p) at P
  rw [P0,P1,P2] at P
  simpa [A,B] using P

theorem bicolor_lower {L:List Nat} {g:Nat→Nat→Bool} {p:Nat→Bool} (sym:∀ a b,g a b=g b a) :
    2*((partA L p).length*(partB L p).length)≤orderedInside L g+bipartiteDistance L p g := by
  rw [←bicolor_total L p,←discrepancy_count L p g sym]
  unfold orderedInside
  rw [←tally_add]
  apply tally_mono
  intro a _
  rw [degree_tally,degree_tally,degree_tally,←tally_add]
  apply tally_mono
  intro b _
  cases x:p a <;> cases y:p b <;> cases z:g a b <;> simp [Bicolor,Mismatch,x,y,z]

theorem weights_unweighted_deficit {n:Nat} {H:List Triple} {p:Nat→Bool}
    (_h:SemicycleSaturated n H) :
    let L:=List.range n
    let G:=orderedInside L (fullCompl H)
    let T:=orderedInside L (shadowBool H)
    T≤G+imbalance L p*imbalance L p+2*bipartiteDistance L p (fullCompl H) := by
  intro L G T
  have P := full_total_partition H n
  change G+T+n=n*n at P
  have E := parts_imbalance_identity (partA L p).length (partB L p).length
  have F : n=(partA L p).length+(partB L p).length := by
    simpa only [L,List.length_range,partA,partB] using length_partition L p
  rw [←F] at E
  change n*n=4*((partA L p).length*(partB L p).length)+imbalance L p*imbalance L p at E
  have B:=bicolor_lower (L:=L) (p:=p) (fullCompl_symm H)
  change _≤G+bipartiteDistance L p (fullCompl H) at B
  omega

end Hypertree
