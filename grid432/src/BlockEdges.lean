import StripBase
import Activate

namespace GridGenus.Thin
open List
set_option autoImplicit false
set_option maxHeartbeats 1400000

def star (m : Point) (u : Fin 3 → Point) : List Dart :=
  [(m,u 0),(m,u 1),(m,u 2)]

def Block.links (b : Block) : List Dart :=
  star b.m b.u ++ star b.r b.v ++
  [(b.v 0,b.u 0),(b.v 1,b.u 1),(b.v 2,b.u 2)] ++
  [(b.l 0,b.u 0),(b.l 1,b.u 1),(b.l 2,b.u 2)]

variable {A B C : Nat} {vs : List Point} {b : Block}

namespace Codes

/-- Number the new vertices 0 through 7 and give all old vertices code 8.
    Even if old attachment points coincide, the three edges to them are
    distinguished by their new ends. -/
def tag (b : Block) (x : Point) : Nat :=
  if b.m=x then 0 else if b.u 0=x then 1 else if b.u 1=x then 2 else
  if b.u 2=x then 3 else if b.r=x then 4 else if b.v 0=x then 5 else
  if b.v 1=x then 6 else if b.v 2=x then 7 else 8

def code (b : Block) (d : Dart) := (tag b d.1, tag b d.2)

theorem old_tag (ho : b.ok vs) (i : Fin 3) : tag b (b.l i) = 8 := by
  have h : b.l i ∉ b.fresh := fun h =>
    (pairwise_append.mp ho.1).2.2 _ h _ (ho.2.1 i) rfl
  simp [Block.fresh] at h
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  simp [tag,Ne.symm h₁,Ne.symm h₂,Ne.symm h₃,Ne.symm h₄,Ne.symm h₅,
    Ne.symm h₆,Ne.symm h₇,Ne.symm h₈]

theorem tags (ho : b.ok vs) :
    tag b b.m=0 ∧ tag b (b.u 0)=1 ∧ tag b (b.u 1)=2 ∧ tag b (b.u 2)=3 ∧
    tag b b.r=4 ∧ tag b (b.v 0)=5 ∧ tag b (b.v 1)=6 ∧ tag b (b.v 2)=7 := by
  have hn : b.fresh.Nodup := (pairwise_append.mp ho.1).1
  simp [Block.fresh] at hn
  obtain ⟨⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇⟩,⟨b₁,b₂,b₃,b₄,b₅,b₆⟩,
    ⟨c₁,c₂,c₃,c₄,c₅⟩,⟨d₁,d₂,d₃,d₄⟩,⟨e₁,e₂,e₃⟩,⟨f₁,f₂⟩,g⟩ := hn
  simp [tag,a₁,a₂,a₃,a₄,a₅,a₆,a₇,b₁,b₂,b₃,b₄,b₅,b₆,c₁,c₂,c₃,c₄,c₅,
    d₁,d₂,d₃,d₄,e₁,e₂,e₃,f₁,f₂,g]

theorem unique (ho : b.ok vs) : (slots b.links).Nodup := by
  obtain ⟨cm,cu,cv,cw,cr,ci,cj,ck⟩ := tags ho
  have nd : ((slots b.links).map (code b)).Nodup := by
    simp only [Block.links,star,cons_append,nil_append,slots_cons,slots,
      flatMap_cons,flatMap_nil,map_cons,map_nil,code,Prod.swap,
      cm,cu,cv,cw,cr,ci,cj,ck,old_tag ho]
    decide
  exact Pairwise.imp (fun {x y} h eq => h (congrArg (code b) eq)) (pairwise_map.mp nd)

theorem edge_info (ho : b.ok vs) {d : Dart} (hd : d ∈ b.links) :
    Step d.1 d.2 ∧ d.1 ∈ b.fresh ++ vs ∧ d.2 ∈ b.fresh := by
  simp only [Block.links,star,mem_append,mem_cons,not_mem_nil,or_false] at hd
  rcases hd with (((rfl|rfl|rfl)|(rfl|rfl|rfl))|(rfl|rfl|rfl))|(rfl|rfl|rfl)
  all_goals
    refine ⟨?_, by simp [Block.fresh,ho.2.1], by simp [Block.fresh]⟩
    first
    | exact (ho.2.2 _).1
    | exact (ho.2.2 _).2.1
    | exact step_rev (ho.2.2 _).2.2.1
    | exact step_rev (ho.2.2 _).2.2.2

theorem slot_info (ho : b.ok vs) {d : Dart} (hd : d ∈ slots b.links) :
    Step d.1 d.2 ∧ d.1 ∈ b.fresh ++ vs ∧ d.2 ∈ b.fresh ++ vs ∧
    (d.1 ∈ b.fresh ∨ d.2 ∈ b.fresh) := by
  simp only [slots,mem_flatMap,mem_cons,not_mem_nil,or_false] at hd
  obtain ⟨e,he,eq⟩ := hd
  obtain ⟨st,h₁,h₂⟩ := edge_info ho he
  have h' : e.2 ∈ b.fresh ++ vs := mem_append.mpr (Or.inl h₂)
  rcases eq with rfl | rfl
  · exact ⟨st,h₁,h',Or.inr h₂⟩
  · exact ⟨step_rev st,h',h₁,Or.inl h₂⟩
end Codes

theorem links_ok (ho : b.ok vs) (hi : ∀ p ∈ b.fresh ++ vs, inside A B C p) :
    (slots b.links).Nodup ∧ slots b.links ⊆ darts A B C ∧
    ∀ d ∈ slots b.links, d.1 ∈ b.fresh ++ vs ∧ d.2 ∈ b.fresh ++ vs ∧
      (d.1 ∈ b.fresh ∨ d.2 ∈ b.fresh) := by
  refine ⟨Codes.unique ho,?_,fun _ h => (Codes.slot_info ho h).2⟩
  intro d hd
  obtain ⟨st,h₁,h₂,_⟩ := Codes.slot_info ho hd
  exact mem_darts.mpr ⟨hi _ h₁,hi _ h₂,st⟩

#print axioms links_ok
end GridGenus.Thin
