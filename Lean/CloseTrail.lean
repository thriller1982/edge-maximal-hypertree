module

public import Completion

@[expose] public section

namespace Hypertree

theorem windows_nodup_of_vertices {H:List Triple} {s:List Nat} (hv:validWindows H s)
    (hn:s.Nodup) : (windows s).Nodup := by
  induction s with
  | nil => simp [windows]
  | cons a s ih =>
    cases s with
    | nil => simp [windows]
    | cons b s =>
      cases s with
      | nil => simp [windows]
      | cons c s =>
        have V : Has H a b c ∧ validWindows H (b::c::s) := hv
        obtain ⟨ha,hn'⟩:=List.nodup_cons.mp hn
        change (canonical a b c::windows (b::c::s)).Nodup
        refine List.nodup_cons.mpr ⟨?_,ih V.2 hn'⟩
        intro M
        exact ha (vertex_mem_of_window V.2 M (vertex_of_canon_left rfl))

theorem windows_append_close (p:List Nat) (a b x:Nat) :
    windows (p++[a,b,x])=windows (p++[a,b])++[canonical a b x] := by
  induction p with
  | nil => rfl
  | cons v p ih =>
    cases p with
    | nil => rfl
    | cons w p =>
      cases p with
      | nil => rfl
      | cons u p => exact congrArg (List.cons (canonical v w u)) ih

theorem valid_append_close {H:List Triple} (p:List Nat) {a b x:Nat}
    (hv:validWindows H (p++[a,b])) (he:Has H a b x) :
    validWindows H (p++[a,b,x]) := by
  induction p with
  | nil => exact ⟨he,True.intro⟩
  | cons v p ih =>
    cases p with
    | nil => exact ⟨hv.1,he,True.intro⟩
    | cons w p =>
      cases p with
      | nil => exact ⟨hv.1,hv.2.1,he,True.intro⟩
      | cons u p => exact ⟨hv.1,ih hv.2⟩

theorem valid_vertex_close {H:List Triple} {a b x:Nat} (p:List Nat)
    (hv:validWindows H (x::p++[a,b])) (hn:(x::p++[a,b]).Nodup)
    (hm:canonical a b x∉H) (d:Distinct a b x) :
    Semicycle (canonical a b x::H) x (p++[a,b]) := by
  let K:=canonical a b x::H
  have hV := validWindows_mono hv (K:=K) (fun e he=>List.mem_cons_of_mem _ he)
  have he : Has K a b x := ⟨d,List.mem_cons_self⟩
  have win := windows_nodup_of_vertices hv hn
  have W : canonical a b x∉windows (x::p++[a,b]) := fun eh=>hm (has_window_mem hv _ eh)
  refine ⟨by simp,?_,?_⟩
  · simp only [List.append_assoc, List.cons_append, List.nil_append]
    change validWindows K ((x::p)++[a,b,x])
    exact valid_append_close (x::p) hV he
  · simp only [List.append_assoc, List.cons_append, List.nil_append]
    change (windows ((x::p)++[a,b,x])).Nodup
    rw [windows_append_close]
    exact List.pairwise_append.mpr ⟨win,by simp,by intro u hu v hv; simp at hv; subst v; exact fun e=>W (e ▸ hu)⟩

end Hypertree
