import Box
import UpperBase
namespace GridGenus
open List
set_option autoImplicit false
set_option grind.warning false
set_option maxHeartbeats 1000000
variable {α β : Type} {A B C : Nat}

def entry (d : Corner) : Dart := (d.p,d.v)
def leave (d : Corner) : Dart := (d.v,d.q)

def walk (s : Dart) : List Corner → Dart → Prop
  | [], t => s = t
  | d::ds, t => s = entry d ∧ walk (leave d) ds t

def closed (w : List Corner) := w ≠ [] ∧ ∃ s, walk s w s

theorem walk_cat {s t : Dart} {l r : List Corner} :
    walk s (l ++ r) t ↔ ∃ x, walk s l x ∧ walk x r t := by
  induction l generalizing s with
  | nil => simp [walk]
  | cons d l ih =>
    simp only [cons_append, walk, ih]; grind

theorem walk_turn {l r : List Corner} (h : closed (l ++ r)) : closed (r ++ l) := by
  obtain ⟨ne,s,hh⟩ := h
  obtain ⟨x,a,b⟩ := walk_cat.mp hh
  exact ⟨by simpa [and_comm] using ne, x, walk_cat.mpr ⟨s,b,a⟩⟩

theorem cyclic_of_closed {w : List Corner} (h : closed w) : cyc w := by
  intro l d r he e t hrot
  subst w
  have turn := walk_turn h
  obtain ⟨_,s,hh⟩ := turn
  rw [cons_append,walk] at hh
  have hh' : walk (leave d) (r ++ l ++ [d]) (leave d) :=
    walk_cat.mpr ⟨s,hh.2, by simp [walk,hh.1]⟩
  rw [hrot, walk] at hh'
  exact Prod.mk.inj hh'.1

theorem walk_even {s t : Dart} {w : List Corner}
    (h : walk s w t) (hg : ∀ d ∈ w, good A B C d) :
    (s.2.x + s.2.y + s.2.z + w.length) % 2 = (t.2.x + t.2.y + t.2.z) % 2 := by
  induction w generalizing s with
  | nil => simp [walk] at h; simp [h]
  | cons d w ih =>
    obtain ⟨rfl,h'⟩ := h
    have hf := ih h' (fun e he => hg e (mem_cons_of_mem _ he))
    have st := (hg d (by simp)).2.2.2.2.1
    simp only [length_cons, entry, leave, Step, close] at *
    omega

theorem closed_ok {w : List Corner} (h : closed w) (hg : ∀ d ∈ w, good A B C d) :
    FaceOK A B C w := by
  refine ⟨hg, cyclic_of_closed h, ?_⟩
  obtain ⟨ne,s,hh⟩ := h
  have ev := walk_even hh hg
  have e : w.length%2 = 0 := by omega
  refine ⟨?_, e⟩
  cases w with
  | nil => contradiction
  | cons d w =>
    have hs : w.length ≠ 1 := by
      intro hw
      obtain ⟨u,rfl⟩ := length_eq_one_iff.mp hw
      simp only [walk, entry, leave, Prod.mk.injEq] at hh
      have back := (hg d (by simp)).2.2.2.2.2
      exact back ((congrArg Prod.fst hh.1).symm.trans
        ((congrArg Prod.fst hh.2.2).symm.trans hh.2.1.2.symm))
    simp only [length_cons] at e ⊢
    omega

/-- Grow a path in a finite balanced directed graph until it closes.
    No total order on the points or choice of a preferred face is needed. -/
theorem grow (s t : Dart) (l : List Corner)
    (h : (s :: l.map entry).Perm (t :: l.map leave)) :
    ∃ a b, l.Perm (a ++ b) ∧ walk t a s ∧ (b.map leave).Perm (b.map entry) := by
  by_cases eq : t = s
  · subst t; exact ⟨[],l, by simp, rfl, h.cons_inv.symm⟩
  have ht : t ∈ l.map entry :=
    (mem_cons.mp (h.symm.subset (mem_cons_self ..))).resolve_left eq
  rcases mem_map.mp ht with ⟨d,hd,rfl⟩
  obtain ⟨x,y,rfl⟩ := mem_iff_append.mp hd
  have p : (x ++ d::y).Perm (d :: (x ++ y)) := perm_middle
  have h₁ := ((p.map entry).symm.cons s).trans (h.trans ((p.map leave).cons (entry d)))
  simp only [map_cons] at h₁
  have h₂ := ((Perm.swap _ _ _).trans h₁).cons_inv
  obtain ⟨a,b,hp,hw,hb⟩ := grow s (leave d) (x++y) h₂
  exact ⟨d::a,b,p.trans (hp.cons d),⟨rfl,hw⟩,hb⟩
termination_by l.length
decreasing_by subst_vars; simp

theorem split_cycles (l : List Corner) (h : (l.map leave).Perm (l.map entry)) :
    ∃ fs : List (List Corner), fs.flatten.Perm l ∧ ∀ w ∈ fs, closed w := by
  cases l with
  | nil => exact ⟨[],Perm.rfl,by simp⟩
  | cons d l =>
    obtain ⟨a,b,hp,hw,hb⟩ := grow (entry d) (leave d) l h.symm
    obtain ⟨fs,hf,hc⟩ := split_cycles b hb
    refine ⟨(d::a)::fs, ?_, ?_⟩
    · simp only [flatten_cons, cons_append]
      exact ((hf.append_left a).trans hp.symm).cons _
    · intro w hmem
      rcases mem_cons.mp hmem with rfl | hw'
      · exact ⟨by simp, entry d, rfl, hw⟩
      · exact hc w hw'
termination_by l.length
decreasing_by subst_vars; have := hp.length_eq; simp at *; omega

/-- A rotation on the grid. 'next p v' follows the incoming dart (p,v).
    At each vertex the neighbours form a single orbit. -/
structure Rotation (A B C : Nat) where
  next : Point → Point → Point
  ok : ∀ {p v}, inside A B C p → inside A B C v → Step p v →
    inside A B C (next p v) ∧ Step v (next p v) ∧ p ≠ next p v
  inj : ∀ {p v q}, inside A B C p → inside A B C v → Step p v →
    inside A B C q → Step q v → next p v = next q v → p = q
  cycle : ∀ {p v q}, inside A B C p → inside A B C v → Step p v →
    inside A B C q → Step q v → ∃ n, Upper.iterate (fun x => next x v) n p = q

def cornerOf (R : Rotation A B C) (d : Dart) : Corner := ⟨d.1,d.2,R.next d.1 d.2⟩
def corners (R : Rotation A B C) := (darts A B C).map (cornerOf R)
def stepD (R : Rotation A B C) (d : Dart) := (d.2,R.next d.1 d.2)

theorem entry_perm (R : Rotation A B C) : (corners R).map entry = darts A B C := by
  simp [corners, Function.comp_def, cornerOf,entry]

theorem mem_corners {R : Rotation A B C} {d : Corner} (h : d ∈ corners R) :
    good A B C d ∧ d.q = R.next d.p d.v := by
  obtain ⟨⟨p,v⟩,hp,rfl⟩ := mem_map.mp h
  obtain ⟨hi,hv,hs⟩ := mem_darts.mp hp
  obtain ⟨hq,ht,ne⟩ := R.ok hi hv hs
  exact ⟨⟨hi,hv,hq,hs,ht,ne⟩,rfl⟩

theorem self_perm [DecidableEq α] {l r : List α} (hn : l.Nodup)
    (he : l.length = r.length) (h : l ⊆ r) : l.Perm r := by
  induction l generalizing r with
  | nil => simp at he; simp; exact List.length_eq_zero_iff.mp he.symm
  | cons d l ih =>
    have hd := h (mem_cons_self ..)
    obtain ⟨x,y,rfl⟩ := mem_iff_append.mp hd
    have p : (x ++ d::y).Perm (d :: (x ++ y)) := perm_middle
    obtain ⟨out,nd⟩ := nodup_cons.mp hn
    refine Perm.trans (Perm.cons d (ih nd (by simp at *; omega) ?_)) p.symm
    intro a ha
    have ha' := p.subset (h (mem_cons_of_mem d ha))
    exact (mem_cons.mp ha').resolve_left (by intro e; subst a; contradiction)

theorem leave_perm (R : Rotation A B C) : ((corners R).map leave).Perm (darts A B C) := by
  unfold corners; rw [map_map]
  refine self_perm (ndmap (nd_darts ..) ?_) (by simp) ?_
  · intro d hd e he eq
    obtain ⟨p,v⟩ := d; obtain ⟨q,w⟩ := e
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (show (v,R.next p v) = (w,R.next q w) from eq)
    subst w
    obtain ⟨hp,hv,hs⟩ := mem_darts.mp hd
    obtain ⟨hq,_,ht⟩ := mem_darts.mp he
    rw [R.inj hp hv hs hq ht h₂]
  · intro e he
    obtain ⟨⟨p,v⟩,hd,rfl⟩ := mem_map.mp he
    obtain ⟨hp,hv,hs⟩ := mem_darts.mp hd
    obtain ⟨hq,ht,_⟩ := R.ok hp hv hs
    exact mem_darts.mpr ⟨hv,hq,ht⟩

structure Faces (R : Rotation A B C) (fs : List (List Corner)) : Prop where
  perm : fs.flatten.Perm (corners R)
  cycles : ∀ w ∈ fs, closed w

theorem has_faces (R : Rotation A B C) : ∃ fs, Faces R fs := by
  have h := leave_perm R
  obtain ⟨fs,hp,hc⟩ := split_cycles (corners R) (by rw [entry_perm]; exact h)
  exact ⟨fs,hp,hc⟩

theorem Faces.ok {R : Rotation A B C} {fs : List (List Corner)} (hf : Faces R fs) :
    ∀ w ∈ fs, FaceOK A B C w := by
  intro w hw
  exact closed_ok (hf.cycles w hw)
    (fun _ hd => (mem_corners (hf.perm.subset (mem_flatten.mpr ⟨_,hw,hd⟩))).1)

end GridGenus

