import BlockEdges
namespace GridGenus.Thin
open List
set_option autoImplicit false
set_option maxHeartbeats 1400000

def Block.stars (b : Block) := star b.m b.u ++ star b.r b.v
def Block.d (b : Block) (i : Fin 3) : Dart := (b.v i,b.u i)
def Block.a (b : Block) (i : Fin 3) : Dart := (b.l i,b.u i)
def Block.M (b : Block) := [b.d 0,b.d 1,b.d 2,(b.d 0).swap,(b.d 1).swap,(b.d 2).swap]

variable {b : Block} {vs : List Point}
open Codes

theorem mark_nd (ho : b.ok vs) : b.M.Nodup := by
  obtain ⟨cm,cu,cv,cw,cr,ci,cj,ck⟩ := tags ho
  have nd : (b.M.map (code b)).Nodup := by
    simp only [Block.M,Block.d,map_cons,map_nil,Prod.swap,code,cu,cv,cw,ci,cj,ck]
    decide
  exact Pairwise.imp (fun {x y} h eq => h (congrArg (code b) eq)) (pairwise_map.mp nd)

theorem leaf_tag (ho : b.ok vs) (i : Fin 3) :
    b.a i ∉ b.M ∧ b.a i ∉ slots b.stars ∧ b.d i ∉ slots b.stars ∧
    (∀ x ∈ b.M ++ slots b.stars, x.2 = b.u i → x ≠ b.d i → x = (b.m,b.u i)) := by
  obtain ⟨cm,cu,cv,cw,cr,ci,cj,ck⟩ := tags ho
  have idx : i=0 ∨ i=1 ∨ i=2 := by omega
  have out : code b (b.a i) ∉ b.M.map (code b) ∧
      code b (b.a i) ∉ (slots b.stars).map (code b) ∧
      code b (b.d i) ∉ (slots b.stars).map (code b) := by
    rcases idx with rfl|rfl|rfl <;>
      simp only [Block.M,Block.stars,star,Block.a,Block.d,cons_append,nil_append,
        slots,flatMap_cons,flatMap_nil,map_cons,map_nil,Prod.swap,code,
        cm,cu,cv,cw,cr,ci,cj,ck,old_tag ho] <;> decide
  refine ⟨fun h => out.1 (mem_map_of_mem h),fun h => out.2.1 (mem_map_of_mem h),
    fun h => out.2.2 (mem_map_of_mem h),?_⟩
  have resolve : ∀ x ∈ b.M ++ slots b.stars,
      tag b x.2 = tag b (b.u i) → x ≠ b.d i → x = (b.m,b.u i) := by
    rcases idx with rfl|rfl|rfl <;>
      simp [Block.M,Block.stars,star,Block.d,slots,Prod.swap,
        cm,cu,cv,cw,cr,ci,cj,ck]
  exact fun x hx he => resolve x hx (congrArg (tag b) he)

theorem star_tags (ho : b.ok vs) :
    (b.stars.map Prod.snd).Nodup ∧ ∀ d ∈ b.stars, ∀ e ∈ b.stars, d.2 ≠ e.1 := by
  obtain ⟨cm,cu,cv,cw,cr,ci,cj,ck⟩ := tags ho
  have nd : ((b.stars.map Prod.snd).map (tag b)).Nodup := by
    simp only [Block.stars,star,cons_append,nil_append,map_cons,map_nil,cu,cv,cw,ci,cj,ck]
    decide
  have sep : ∀ d ∈ b.stars, ∀ e ∈ b.stars, tag b d.2 ≠ tag b e.1 := by
    simp [Block.stars,star,cm,cu,cv,cw,cr,ci,cj,ck]
  exact ⟨Pairwise.imp (fun {x y} h eq => h (congrArg (tag b) eq)) (pairwise_map.mp nd),
    fun d hd e he eq => sep d hd e he (congrArg (tag b) eq)⟩

#print axioms mark_nd
#print axioms leaf_tag
#print axioms star_tags
end GridGenus.Thin
