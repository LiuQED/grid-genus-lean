import StripBase
/-!
A spanning sequence for a (2a+1) × (2b+1) × 2 grid.
Complete the x=0 plane, then add the pairs of sections from left to right.
Consecutive stars alternate layers on their common y-row. Finally attach any
remaining vertices, using only single edges, without changing the block count.
-/
namespace GridGenus.Thin
open List
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Sections
variable {A B C a b i j k n : Nat} {p : Point} {zs vs : List Point}

def origin : Point := ⟨0,0,0⟩

theorem distinct (h : Build k vs) : vs.Nodup := by
  induction h with
  | root => simp
  | twig _ _ hn _ ih => exact nodup_cons.mpr ⟨hn, ih⟩
  | block b _ hb _ => exact hb.1

theorem append_one (h : Build k vs) (sub : vs ⊆ points A B C)
    (hp : p ∈ points A B C) (edge : p=origin ∨ ∃ v ∈ vs, Step p v)
    (root : origin ∈ vs) :
    ∃ ws, Build k ws ∧ vs ⊆ ws ∧ ws ⊆ points A B C ∧ p ∈ ws := by
  by_cases present : p ∈ vs
  · exact ⟨vs,h,Subset.refl _,sub,present⟩
  rcases edge with rfl|⟨v,hv,st⟩
  · contradiction
  exact ⟨p::vs,Build.twig h hv present st,
    fun _ h' => mem_cons_of_mem _ h',
    fun _ h' => (mem_cons.mp h').elim (fun eq => eq ▸ hp) (fun hm => sub hm),
    mem_cons_self ..⟩

/-- Every point except the origin has a predecessor of smaller coordinate sum. -/
theorem predecessor (hp : p ∈ points A B C) (hn : p ≠ origin) :
    ∃ v ∈ points A B C, Step p v ∧ v.x+v.y+v.z < p.x+p.y+p.z := by
  cases p with
  | mk x y z =>
    simp only [mem_points,inside] at hp
    by_cases hx : 0 < x
    · refine ⟨⟨x-1,y,z⟩,?_⟩
      simp [inside,Step,close] <;> omega
    by_cases hy : 0 < y
    · refine ⟨⟨x,y-1,z⟩,?_⟩
      simp [inside,Step,close] <;> omega
    have hz : 0 < z := by
      apply Nat.pos_of_ne_zero
      intro he
      exact hn (by rw [show x=0 by omega,show y=0 by omega,he];rfl)
    refine ⟨⟨x,y,z-1⟩,?_⟩
    simp [inside,Step,close] <;> omega

theorem attach {p : Point} (h : Build k vs) (sub : vs ⊆ points A B C)
    (root : origin ∈ vs) (hp : p ∈ points A B C) :
    ∃ ws, Build k ws ∧ vs ⊆ ws ∧ ws ⊆ points A B C ∧ p ∈ ws := by
  by_cases hn : p=origin
  · exact append_one h sub hp (Or.inl hn) root
  obtain ⟨v,hv,step,lower⟩ := predecessor hp hn
  obtain ⟨us,hu,su,ub,vu⟩ := attach h sub root hv
  obtain ⟨ws,hw,uw,wb,pw⟩ := append_one hu ub hp (Or.inr ⟨v,vu,step⟩) (su root)
  exact ⟨ws,hw,Subset.trans su uw,wb,pw⟩
termination_by p.x+p.y+p.z

theorem extend_to (h : Build k vs) (sub : vs ⊆ points A B C)
    (root : origin ∈ vs) (targets : List Point) (ht : targets ⊆ points A B C) :
    ∃ ws, Build k ws ∧ vs ⊆ ws ∧ ws ⊆ points A B C ∧ targets ⊆ ws := by
  induction targets generalizing vs with
  | nil => exact ⟨vs,h,Subset.refl _,sub,by simp⟩
  | cons p t ih =>
    obtain ⟨us,hu,su,ub,pu⟩ := attach h sub root (ht (mem_cons_self ..))
    obtain ⟨ws,hw,uw,wb,tw⟩ :=
      ih hu ub (su root) (fun _ ht' => ht (mem_cons_of_mem _ ht'))
    refine ⟨ws,hw,Subset.trans su uw,wb,?_⟩
    intro a ha
    rcases mem_cons.mp ha with rfl|hat
    · exact uw pu
    · exact tw hat

theorem complete (h : Build k vs) (sub : vs ⊆ points A B C)
    (root : origin ∈ vs) :
    ∃ ws, Build k ws ∧ ws.Perm (points A B C) := by
  obtain ⟨ws,hw,_,wb,bw⟩ := extend_to h sub root _ (Subset.refl _)
  exact ⟨ws,hw,same_list (distinct hw) (nd_points ..) (fun _ => ⟨fun h' => wb h',fun h' => bw h'⟩)⟩

def center (x j : Nat) : Point := ⟨x,2*j+1,j%2⟩

def leaf (x j : Nat) : Fin 3 → Point
  | 0 => ⟨x,2*j,j%2⟩
  | 1 => ⟨x,2*j+2,j%2⟩
  | 2 => ⟨x,2*j+1,1-j%2⟩

def strip (i j : Nat) : Block where
  m := center (2*i+1) j
  r := center (2*i+2) j
  u := leaf (2*i+1) j
  v := leaf (2*i+2) j
  l := leaf (2*i) j

theorem index (s : Fin 3) : s=0 ∨ s=1 ∨ s=2 := by omega

theorem strip_steps (i j : Nat) (s : Fin 3) :
    Step (strip i j).m ((strip i j).u s) ∧ Step (strip i j).r ((strip i j).v s) ∧
    Step ((strip i j).u s) ((strip i j).v s) ∧
    Step ((strip i j).u s) ((strip i j).l s) := by
  rcases index s with rfl|rfl|rfl <;>
    simp [strip,center,leaf,Step,close] <;> omega

theorem leaf_mem {x : Nat} (hx : x < A) (hj : j < b) (s : Fin 3) :
    leaf x j s ∈ points A (2*b+1) 2 := by
  rcases index s with rfl|rfl|rfl <;> simp only [mem_points,inside,leaf] <;> omega

theorem right_mem (i j : Nat) (s : Fin 3) :
    leaf (2*i+2) j s ∈ (strip i j).fresh := by
  rcases index s with rfl|rfl|rfl <;> simp [Block.fresh,strip]

theorem nodup_fresh (i j : Nat) : (strip i j).fresh.Nodup := by
  simp [Block.fresh,strip,center,leaf]
  omega

/-- The three prescribed attachment points are distinct from one another as
    well as from the eight new vertices, even though Build allows sharing. -/
theorem eleven_distinct (i j : Nat) :
    ((strip i j).fresh ++ [(strip i j).l 0,(strip i j).l 1,(strip i j).l 2]).Nodup := by
  simp [Block.fresh,strip,center,leaf]
  omega


theorem strip_coords (hp : p ∈ (strip i j).fresh) :
    2*i < p.x ∧ p.x ≤ 2*i+2 ∧ 2*j ≤ p.y ∧ p.y ≤ 2*j+2 ∧ p.z < 2 ∧
    (p.y ≠ 2*j+1 → p.z = j%2) := by
  simp only [Block.fresh,strip,mem_cons,not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [center,leaf] <;> omega

theorem strip_unique {t : Nat} (hj : p ∈ (strip i j).fresh)
    (ht : p ∈ (strip i t).fresh) : j=t := by
  obtain ⟨_,_,jl,jr,_,jz⟩ := strip_coords hj
  obtain ⟨_,_,tl,tr,_,tz⟩ := strip_coords ht
  by_cases jmid : p.y = 2*j+1
  · omega
  by_cases tmid : p.y = 2*t+1
  · omega
  have h₁ := jz jmid
  have h₂ := tz tmid
  omega

theorem grow_pair (h : Build k vs) (bound : vs ⊆ points (2*i+1) (2*b+1) 2)
    (old : ∀ t < b, ∀ s, leaf (2*i) t s ∈ vs) (n : Nat) (hn : n ≤ b) :
    ∃ ws, Build (k+n) ws ∧ vs ⊆ ws ∧
      (∀ t < n, ∀ s, leaf (2*i+2) t s ∈ ws) ∧
      (∀ p ∈ ws, p ∈ vs ∨ ∃ t < n, p ∈ (strip i t).fresh) := by
  induction n with
  | zero => exact ⟨vs,h,Subset.refl _,by simp,fun _ hp => Or.inl hp⟩
  | succ n ih =>
    obtain ⟨us,hu,vu,prev,descr⟩ := ih (by omega)
    have ok : (strip i n).ok us := by
      refine ⟨ndcat (nodup_fresh i n) (distinct hu) ?_,
        fun s => vu (old n hn s), strip_steps i n⟩
      intro p hp pu
      rcases descr p pu with hv|⟨t,ht,mem⟩
      · have lt := (mem_points.mp (bound hv)).1
        have gt := (strip_coords hp).1
        omega
      · have := strip_unique hp mem
        omega
    refine ⟨(strip i n).fresh ++ us,Build.block (strip i n) hu ok,
      fun _ hp => mem_append.mpr (Or.inr (vu hp)),?_,?_⟩
    · intro t ht s
      by_cases eq : t = n
      · subst t; exact mem_append.mpr (Or.inl (right_mem i n s))
      exact mem_append.mpr (Or.inr (prev t (by omega) s))
    · intro p hp
      rcases mem_append.mp hp with hf|hu'
      · exact Or.inr ⟨n,by omega,hf⟩
      rcases descr p hu' with hv|⟨t,ht,hf⟩
      · exact Or.inl hv
      exact Or.inr ⟨t,by omega,hf⟩

theorem frames (a b : Nat) :
    ∃ vs, Build (a*b) vs ∧ vs ⊆ points (2*a+1) (2*b+1) 2 ∧
      origin ∈ vs ∧ (∀ t < b, ∀ s, leaf (2*a) t s ∈ vs) := by
  induction a with
  | zero =>
    have root : origin ∈ points 1 (2*b+1) 2 := by simp [inside,origin]
    have sub : [origin] ⊆ points 1 (2*b+1) 2 := by simpa using root
    obtain ⟨vs,hv,pv⟩ := complete (Build.root origin) sub (by simp)
    rw [Nat.zero_mul]
    exact ⟨vs,hv,pv.subset,pv.symm.subset root,
      fun _ ht s => pv.symm.subset (leaf_mem (by decide) ht s)⟩
  | succ a ih =>
    obtain ⟨vs,hv,bound,root,old⟩ := ih
    obtain ⟨ws,hw,vw,leaves,descr⟩ := grow_pair hv bound old b (Nat.le_refl _)
    rw [Nat.succ_mul,show 2*(a+1)=2*a+2 by omega]
    refine ⟨ws,hw,?_,vw root,leaves⟩
    intro p hp
    rcases descr p hp with hv'|⟨t,ht,pt⟩
    · have hx := mem_points.mp (bound hv')
      simp only [inside,mem_points] at hx ⊢
      omega
    · have hx := strip_coords pt
      simp only [inside,mem_points]
      omega
end Sections

/-- A spanning attachment sequence with a*b pair-of-star blocks.
    The construction is also valid when one of the section counts is zero. -/
theorem strips (a b : Nat) (_ha : 1 ≤ a) (_hb : 1 ≤ b) :
    ∃ vs, Build (a*b) vs ∧ vs.Perm (points (2*a+1) (2*b+1) 2) := by
  obtain ⟨vs,hv,sub,root,_⟩ := Sections.frames a b
  exact Sections.complete hv sub root

#print axioms strips
end GridGenus.Thin
