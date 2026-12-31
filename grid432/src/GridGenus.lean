import Std

/-!
  Odd-line counts for three-dimensional rectangular grids.
  Lean 4.19.0, no Mathlib. This file works at the level of decomposed
  facial traces. See the manuscript for the geometric input.
-/

namespace GridGenus
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {α : Type} [DecidableEq α]

/-- List of all line labels, with each label present once. -/
structure UniverseOf (α : Type) where
  keys : List α
  uniq : keys.Nodup
  all : ∀ x, x ∈ keys

def foldSum (l : List α) (f : α → Nat) : Nat := (l.map f).sum

omit [DecidableEq α] in
theorem distribute (l : List α) (f g : α → Nat) :
    foldSum l (fun x => f x + g x) = foldSum l f + foldSum l g := by
  induction l with
  | nil => simp [foldSum]
  | cons a l ih =>
    change f a + g a + foldSum l _ = (f a + foldSum l f) + (g a + foldSum l g)
    rw [ih]; omega

theorem totalIndicator (l : List α) (a : α) (hn : l.Nodup) :
    foldSum l (fun b => if a = b then 1 else 0) = if a ∈ l then 1 else 0 := by
  induction l with
  | nil => simp [foldSum]
  | cons b l ih =>
    obtain ⟨notin, tail⟩ := List.nodup_cons.mp hn
    change (if a = b then 1 else 0) + foldSum l _ = _
    rw [ih tail]
    by_cases h : a = b
    · subst b; simp [notin]
    · simp [h]

theorem totalCount (U : UniverseOf α) (w : List α) :
    foldSum U.keys (fun k => w.count k) = w.length := by
  induction w with
  | nil =>
    generalize U.keys = ks
    induction ks with
    | nil => rfl
    | cons a l ih =>
      change List.count a ([] : List α) + foldSum l _ = _
      rw [ih]; rfl
  | cons a w ih =>
    have h : (fun k => (a :: w).count k) =
        fun k => (if a = k then 1 else 0) + w.count k := by
      funext k
      by_cases hk : a = k
      · subst k; simp [Nat.add_comm]
      · simp [hk]
    rw [h, distribute, totalIndicator _ _ U.uniq, if_pos (U.all a), ih]
    simp [Nat.add_comm]

def odd (U : UniverseOf α) (w : List α) :=
  foldSum U.keys (fun k => w.count k % 2)
def used (U : UniverseOf α) (w : List α) :=
  foldSum U.keys (fun k => if w.count k = 0 then 0 else 1)

theorem basics (U : UniverseOf α) (w : List α) :
    odd U w ≤ used U w ∧ used U w ≤ w.length ∧ odd U w % 2 = w.length % 2 := by
  unfold odd used
  rw [← totalCount U w]
  generalize U.keys = ks
  induction ks with
  | nil => simp [foldSum]
  | cons a l ih =>
    simp only [foldSum, List.map_cons, List.sum_cons] at *
    split <;> omega

theorem odd_append (U : UniverseOf α) (a b : List α) :
    odd U (a ++ b) ≤ odd U a + odd U b := by
  unfold odd
  generalize U.keys = ks
  induction ks with
  | nil => simp [foldSum]
  | cons x l ih =>
    simp only [foldSum, List.map_cons, List.sum_cons, List.count_append] at *
    omega


theorem used_cons (U : UniverseOf α) (a : α) (w : List α) :
    used U (a :: w) = used U w + (if a ∈ w then 0 else 1) := by
  by_cases mem : a ∈ w
  · have h : (fun k => if (a :: w).count k = 0 then 0 else 1) =
             (fun k => if w.count k = 0 then 0 else 1) := by
      funext k
      simp only [List.count_eq_zero, List.mem_cons]
      by_cases he : a = k
      · subst k; simp [mem]
      · simp [Ne.symm he]
    unfold used
    rw [h, if_pos mem, Nat.add_zero]
  · have h : (fun k => if (a :: w).count k = 0 then 0 else 1) =
        (fun k => (if w.count k = 0 then 0 else 1) + (if a = k then 1 else 0)) := by
      funext k
      by_cases he : a = k
      · subst k; simp [mem, List.count_eq_zero]
      · simp [he]
    unfold used
    rw [h, distribute, totalIndicator _ _ U.uniq, if_pos (U.all a), if_neg mem]

/-- A planar non-backtracking circuit visits every attained level at least twice. -/
def Repeated (w : List α) := ∀ k, w.count k ≠ 1

theorem repeated_bounds (U : UniverseOf α) (w : List α) (h : Repeated w) :
    odd U w + 2 * used U w ≤ w.length := by
  unfold odd used
  rw [← totalCount U w]
  generalize U.keys = ks
  induction ks with
  | nil => simp [foldSum]
  | cons a l ih =>
    simp only [foldSum, List.map_cons, List.sum_cons] at *
    have h' := h a
    split <;> omega

/-- For length six a cyclic non-backtracking walk cannot stay in a 2 by 2 box. -/
theorem planar (U : UniverseOf α) (x y : List α)
    (h : x.length = y.length) (hn : 4 ≤ x.length) (ev : x.length % 2 = 0)
    (hx : Repeated x) (hy : Repeated y)
    (six : x.length = 6 → 5 ≤ used U x + used U y) :
    odd U (x ++ y) + 4 ≤ x.length := by
  have := odd_append U x y
  have b₁ := basics U x
  have b₂ := basics U y
  have r₁ := repeated_bounds U x hx
  have r₂ := repeated_bounds U y hy
  by_cases h6 : x.length = 6
  · have := six h6
    omega
  · omega

/-- Consecutive internal points in a run share a row or a column. -/
def Linked : List (α × α) → Prop
  | [] | [_] => True
  | a :: b :: t => (a.1 = b.1 ∨ a.2 = b.2) ∧ Linked (b :: t)

def marks (p : List (α × α)) : List α := p.flatMap fun a => [a.1, a.2]

theorem run_bound (U : UniverseOf α) (p : List (α × α)) (hp : Linked p) :
    used U (marks p) ≤ p.length + 1 := by
  induction p with
  | nil => have h := (basics U (marks [])).2.1
           exact Nat.le_trans h (by simp [marks])
  | cons a p ih =>
    cases p with
    | nil =>
      have h := (basics U (marks [a])).2.1
      simpa [marks] using h
    | cons b t =>
      obtain ⟨same, tail⟩ := hp
      have hi := ih tail
      change used U (a.1 :: a.2 :: marks (b :: t)) ≤ _
      rw [used_cons, used_cons, List.length_cons]
      cases same with
      | inl e =>
        have hem : a.1 ∈ a.2 :: marks (b :: t) := by simp [marks, e]
        rw [if_pos hem]; split <;> omega
      | inr e =>
        have hem : a.2 ∈ marks (b :: t) := by simp [marks, e]
        rw [if_pos hem]; split <;> omega


/-- z is either endpoint of its range on a cap. A run with t internal points
    takes t+2 steps. Count all row and column labels, even the outside rows.
    For multiple runs, each gap contributes at least one unmarked position. -/
inductive Blocks : Nat → Nat → List α → Prop where
  | empty : Blocks 0 0 []
  | more {p : List (α × α)} {q tail : List α} {k n g : Nat} :
      Linked p → q.length + 1 ≤ g → Blocks k n tail →
      Blocks (k+1) (p.length + 2 + g + n) (marks p ++ (q ++ tail))

theorem blocks_bound (U : UniverseOf α) {n r : Nat} {w : List α}
    (h : Blocks r n w) : odd U w + 2*r ≤ n := by
  induction h with
  | empty => have := basics U []; simp only [List.length_nil] at this; omega
  | @more p q tail k n g hp hq _ ih =>
    have := run_bound U p hp
    have h1 := basics U (marks p)
    have h2 := basics U q
    have h3 := odd_append U (marks p) (q ++ tail)
    have h4 := odd_append U q tail
    omega

/-- One gap between two ends of the same cap run. The first and last
    positions cannot score. The remaining string is empty, has a missed
    position, or has the same side-height label at its two distinct ends. -/
inductive SingleGap : Nat → List α → Prop where
  | two : SingleGap 2 []
  | miss {n : Nat} {w : List α} : w.length + 3 ≤ n → SingleGap n w
  | back (a : α) (w : List α) : SingleGap (w.length + 4) (a :: (w ++ [a]))

theorem one_run (U : UniverseOf α) (p : List (α × α)) (q : List α)
    {g : Nat} (hp : Linked p) (hg : SingleGap g q)
    (even : (p.length + 2 + g) % 2 = 0) :
    odd U (marks p ++ q) + 4 ≤ p.length + 2 + g := by
  have run := run_bound U p hp
  have b := basics U (marks p)
  have h := odd_append U (marks p) q
  have b' := basics U q
  cases hg with
  | two =>
    have len : (marks p).length = 2*p.length := by
      clear hp even h b run
      induction p with
      | nil => rfl
      | cons a t ih =>
        change (a.1 :: a.2 :: marks t).length = _
        simp only [List.length_cons]; omega
    simp only [List.append_nil, List.length_nil] at *
    omega
  | miss hq => omega
  | back a w =>
    have hb := (basics U (w ++ [a])).2.1
    have hm : a ∈ w ++ [a] := by simp
    rw [used_cons, if_pos hm] at b'
    rw [List.length_append, List.length_singleton] at hb
    omega


/-- In the absence of cap visits, count only internal points of side runs. -/
inductive Sides : Nat → Nat → List α → Prop where
  | empty : Sides 0 0 []
  | more {p tail : List α} {n r : Nat} :
      Sides r n tail → Sides (r+1) (p.length + 2 + n) (p ++ tail)

omit [DecidableEq α] in
theorem side_bound {n r : Nat} {w : List α} (h : Sides r n w) :
    w.length + 2*r = n := by
  induction h with
  | empty => rfl
  | more _ ih => rw [List.length_append]; omega

/-- The five kinds of records obtained from a facial boundary. For a planar
    walk both coordinate lists are included (unused lines may have labels).
    endRun and manyEnds are the cases with one and several cap runs.
    In sideOnly, n counts the positions on the sides, d the remaining ones. -/
inductive Trace (U : UniverseOf α) : Nat → List α → Prop where
  | flat (x y : List α) :
      x.length = y.length → 4 ≤ x.length → x.length % 2 = 0 →
      Repeated x → Repeated y →
      (x.length = 6 → 5 ≤ used U x + used U y) →
      Trace U x.length (x ++ y)
  | endRun {p : List (α × α)} {q : List α} {g : Nat} :
      Linked p → SingleGap g q → (p.length + 2 + g) % 2 = 0 →
      Trace U (p.length + 2 + g) (marks p ++ q)
  | manyEnds {r n : Nat} {w : List α} :
      2 ≤ r → Blocks r n w → Trace U n w
  | sideOnly {r n d : Nat} {w : List α} :
      1 ≤ r → (r = 1 → 2 ≤ d) → Sides r n w → Trace U (n + d) w
  | zero {n : Nat} : 4 ≤ n → Trace U n []

theorem local_bound {U : UniverseOf α} {n : Nat} {w : List α}
    (tr : Trace U n w) : odd U w + 4 ≤ n := by
  cases tr with
  | flat x y e h he hx hy hs => exact planar U x y e h he hx hy hs
  | endRun hp hg he => exact one_run U _ _ hp hg he
  | manyEnds hr hb => have := blocks_bound U hb; omega
  | @sideOnly r n d w hr hd hs =>
    have := side_bound hs
    have := basics U w
    by_cases h : r = 1
    · have := hd h; omega
    · omega
  | zero h =>
    have := basics U []
    simp only [List.length_nil] at this
    omega

/-- A list of facial traces with their total excess over four. -/
inductive Atlas (U : UniverseOf α) : Nat → List α → Prop where
  | empty : Atlas U 0 []
  | cons {n s : Nat} {w ws : List α} :
      Trace U n w → Atlas U s ws → Atlas U ((n-4) + s) (w ++ ws)

theorem atlas_bound {U : UniverseOf α} {s : Nat} {w : List α}
    (h : Atlas U s w) : odd U w ≤ s := by
  induction h with
  | empty => have := basics U []; simp only [List.length_nil] at this; omega
  | @cons n s w ws tr _ ih =>
    have := local_bound tr
    have := odd_append U w ws
    omega

/-- Select a subset of labels, all of odd multiplicity. -/
theorem demand (U : UniverseOf α) (w : List α) (want : α → Bool)
    (hp : ∀ k, want k = true → w.count k % 2 = 1) :
    (U.keys.filter want).length ≤ odd U w := by
  unfold odd
  generalize U.keys = ks
  induction ks with
  | nil => simp [foldSum]
  | cons a l ih =>
    simp only [foldSum, List.map_cons, List.sum_cons, List.filter_cons] at *
    split
    · next ha =>
        rw [List.length_cons, hp a ha]
        omega
    · omega

theorem line_odd {d m : Nat} (h : d % 2 = 1) (hm : m + 2 = 3*d) :
    m % 2 = 1 := by omega

/-- Passage from label counts to Euler's formula. base = 8+2(E-2V).
    u is the proposed genus. The threshold need only be within seven. -/
theorem euler_bound {U : UniverseOf α} {s : Nat} {w : List α}
    (tr : Atlas U s w) (want : α → Bool)
    (hp : ∀ k, want k = true → w.count k % 2 = 1)
    (base g u : Int) (euler : 8*g = base + s)
    (enough : 8*u ≤ base + (U.keys.filter want).length + 7) :
    u ≤ g := by
  have h := atlas_bound tr
  have h' := demand U w want hp
  omega


def baseTerm (a b c : Int) : Int := 8 + 2*(a*b*c - a*b - a*c - b*c)

theorem oneOdd {U : UniverseOf α} {s : Nat} {w : List α}
    (tr : Atlas U s w) (want : α → Bool) (a b c : Nat)
    (ha : a % 2 = 1)
    (hits : ∀ k, want k = true → w.count k + 2 = 3*a)
    (size : (U.keys.filter want).length = 2*(b-2) + 2*(c-4))
    (g u : Int) (euler : 8*g = baseTerm a b c + s)
    (goal : 4*u = ((a : Int)-1)*((b : Int)*c-b-c)) :
    u ≤ g := by
  apply euler_bound tr want (fun k hk => line_odd ha (hits k hk)) _ _ _ euler
  unfold baseTerm
  simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one,
    ← Int.mul_assoc] at goal
  omega

theorem twoOrThreeOdd {U : UniverseOf α} {s : Nat} {w : List α}
    (tr : Atlas U s w) (want : α → Bool) (a b c : Nat)
    (ha : a % 2 = 1) (hb : b % 2 = 1)
    (hits : ∀ k, want k = true → w.count k + 2 = 3*a ∨ w.count k + 2 = 3*b)
    (size : (U.keys.filter want).length = 2*(a-2) + 2*(b-2) + 2*(c-4))
    (g u : Int) (euler : 8*g = baseTerm a b c + s)
    (goal : 4*u = ((a : Int)-1)*((b : Int)-1)*((c : Int)-1)) :
    u ≤ g := by
  have hp : ∀ k, want k = true → w.count k % 2 = 1 := by
    intro k hk
    cases hits k hk with
    | inl h => exact line_odd ha h
    | inr h => exact line_odd hb h
  apply euler_bound tr want hp _ _ _ euler
  unfold baseTerm
  simp only [Int.sub_mul, Int.mul_sub, Int.one_mul, Int.mul_one,
    ← Int.mul_assoc] at goal
  omega



/- Additional geometric checks. Orient z by distance from the visited cap,
   so that the two exterior neighbours have z = 1. -/
structure Point where
  x : Nat
  y : Nat
  z : Nat
deriving DecidableEq

def close (x y : Nat) := x+1=y ∨ y+1=x
def Step (a b : Point) : Prop :=
  (close a.x b.x ∧ a.y=b.y ∧ a.z=b.z) ∨
  (close a.y b.y ∧ a.x=b.x ∧ a.z=b.z) ∨
  (close a.z b.z ∧ a.x=b.x ∧ a.y=b.y)

def front (t : List Point) (r : Point) : Point :=
  match t with
  | [] => r
  | a::_ => a

def Trail (l : Point) : List Point → Point → Prop
  | [], r => Step l r
  | a::ts, r => Step l a ∧ l ≠ front ts r ∧ Trail a ts r

def onSide (B C : Nat) (l a b : Point) : Bool :=
  decide ((a.y=0 ∨ a.y+1=B) ∧ 2 ≤ a.z ∧ a.z+3 ≤ C ∧
          l.y=a.y ∧ a.y=b.y)

variable (B C : Nat) (label : Nat → Nat → α)

def samples (l : Point) : List Point → Point → List α
  | [], _ => []
  | a::ts, r =>
    let tail := samples a ts r
    if onSide B C l a (front ts r) then label a.y a.z :: tail else tail

omit [DecidableEq α] in
theorem samples_size (l r : Point) (ts : List Point) :
    (samples B C label l ts r).length ≤ ts.length := by
  induction ts generalizing l with
  | nil => simp [samples]
  | cons a ts ih =>
    have := ih a
    simp only [samples, List.length_cons]
    split <;> simp <;> omega

omit [DecidableEq α] in
theorem sat {l r a : Point} {ts : List Point}
    (h : (samples B C label l (a::ts) r).length = (a::ts).length) :
    (2 ≤ a.z ∧ l.y=a.y ∧ a.y=(front ts r).y) ∧
    samples B C label l (a::ts) r = label a.y a.z :: samples B C label a ts r ∧
    (samples B C label a ts r).length = ts.length := by
  have sz := samples_size B C label a r ts
  simp only [samples, List.length_cons] at h ⊢
  by_cases e : onSide B C l a (front ts r) = true
  · simp only [e, if_true, List.length_cons] at h ⊢
    simp only [onSide, decide_eq_true_eq] at e
    exact ⟨⟨e.2.1, e.2.2.2⟩,True.intro,by omega⟩
  · simp only [if_neg e] at h;omega

omit [DecidableEq α] in
theorem near_end {a b : Point} (s : Step a b)
    (ha : a.z = 1) (hb : 2 ≤ b.z) : b.z = 2 ∧ a.x = b.x ∧ a.y = b.y := by
  unfold Step close at s
  omega

omit [DecidableEq α] in
theorem last_sample {l r a : Point} {ts : List Point}
    (t : Trail l (a::ts) r) (hr : r.z = 1)
    (h : (samples B C label l (a::ts) r).length = (a::ts).length) :
    ∃ w, samples B C label l (a::ts) r = w ++ [label l.y 2] := by
  induction ts generalizing l a with
  | nil =>
    obtain ⟨⟨hz,hy,_⟩,e,_⟩ := sat B C label h
    have tr : Step a r := t.2.2
    have h2 : a.z=2 := by unfold Step close at tr; omega
    exact ⟨[],by rw [e,h2,hy];rfl⟩
  | cons b ts ih =>
    obtain ⟨⟨_,hy,_⟩,e,full⟩ := sat B C label h
    obtain ⟨w,he⟩ := ih t.2.2 full
    exact ⟨label a.y a.z :: w, by rw [e,he,hy];rfl⟩

omit [DecidableEq α] in
theorem gap_from_steps {l r : Point} {ts : List Point}
    (t : Trail l ts r) (hl : l.z = 1) (hr : r.z = 1) :
    SingleGap (ts.length + 2) (samples B C label l ts r) := by
  by_cases e : (samples B C label l ts r).length = ts.length
  · cases ts with
    | nil => exact SingleGap.two
    | cons a ts =>
      obtain ⟨⟨hz,_,_⟩,eq1,full⟩ := sat B C label e
      obtain ⟨az,ax,ay⟩ := near_end t.1 hl hz
      cases ts with
      | nil =>
        have tr : Step a r := t.2.2
        have hne : l ≠ r := t.2.1
        have e₁ : l.x=r.x := by unfold Step close at tr;omega
        have e₂ : l.y=r.y := by unfold Step close at tr;omega
        exfalso
        apply hne
        cases l;cases r;simp_all
      | cons b ts =>
        obtain ⟨w,hw⟩ := last_sample B C label t.2.2 hr full
        rw [eq1,hw,az]
        rw [hw,List.length_append,List.length_singleton,List.length_cons] at full
        have size : (a :: b :: ts).length + 2 = w.length + 4 := by
          simp only [List.length_cons]; omega
        rw [size];exact SingleGap.back _ _
  · have := samples_size B C label l r ts
    exact SingleGap.miss (by omega)



def xyPairs (x y : Nat → α) (w : List Point) : List (α × α) :=
  w.map (fun v => (x v.x, y v.y))

def Steps : List Point → Prop
  | [] | [_] => True
  | a::b::t => Step a b ∧ Steps (b::t)

omit [DecidableEq α] in
theorem linked_xy (x y : Nat → α) {w : List Point} (h : Steps w) :
    Linked (xyPairs x y w) := by
  induction w with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil => trivial
    | cons b t =>
      have st : Step a b := h.1
      have eq : a.x = b.x ∨ a.y = b.y := by unfold Step at st; rcases st with h | h | h <;> simp [h.2.1]
      exact ⟨eq.imp (congrArg x) (congrArg y), ih h.2⟩

/-- The delicate single-run estimate, from the actual grid steps
    between internal points and between the two depth-one points. -/
theorem single_from_steps (U : UniverseOf α) (x y : Nat → α)
    {l r : Point} {inside middle : List Point}
    (walk : Steps inside) (out : Trail l middle r)
    (hl : l.z = 1) (hr : r.z = 1)
    (he : (inside.length + middle.length + 4) % 2 = 0) :
    odd U (marks (xyPairs x y inside) ++ samples B C label l middle r)
      ≤ inside.length + middle.length := by
  have len : (xyPairs x y inside).length = inside.length := by simp [xyPairs]
  have h := one_run U _ _ (linked_xy x y walk)
    (gap_from_steps B C label out hl hr) (by omega)
  omega

#print axioms local_bound
#print axioms single_from_steps
#print axioms oneOdd
#print axioms twoOrThreeOdd
end GridGenus

