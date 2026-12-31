import Planar
/-!
From a cyclic list of genuine grid corners to the local inequality.
A cut keeps a sentinel corner at its right end, so even the last join is checked.
-/
namespace GridGenus
namespace FaceLocal
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {A B C : Nat} {d e f : Corner} {l t w : List Corner}
variable {α : Type} [DecidableEq α]

def Wall (C z : Nat) := z = 0 ∨ z+1=C

def Path (e : Corner) : List Corner → Prop
  | [] => True
  | a::u => joins a (u.headD e) ∧ Path e u

theorem path_iff : Path e w ↔ ∀ a d r, w = a ++ d::r → joins d (r.headD e) := by
  induction w with
  | nil => simp [Path]
  | cons b w ih =>
    constructor
    · intro h a d r hq
      cases a with
      | nil =>
        simp at hq
        obtain ⟨rfl,rfl⟩ := hq
        exact h.1
      | cons a s =>
        simp at hq
        exact ih.mp h.2 _ _ _ hq.2
    · intro h
      exact ⟨h [] _ _ rfl, ih.mpr (fun a d r hq => h (b::a) d r (by simp [hq]))⟩

theorem path_app : Path e (l ++ t) ↔ Path (t.headD e) l ∧ Path e t := by
  induction l with
  | nil => simp [Path]
  | cons d l ih =>
    have head : (l ++ t).headD e = l.headD (t.headD e) := by cases l <;> rfl
    simp only [List.cons_append, Path, head, ih, and_assoc]

theorem headJoins {d : Corner} {w : List Corner}
    (h : ∀ x t, w ++ [e] = x::t → joins d x) : joins d (w.headD e) := by
  cases w with
  | nil => exact h e [] rfl
  | cons a t => exact h a (t ++ [e]) rfl

theorem cut_path (h : cyc (l ++ d::t)) : Path d (d::(t ++ l)) := by
  constructor
  · exact headJoins (h l d t rfl)
  rw [path_app]
  constructor
  · apply path_iff.mpr
    intro a b r eq
    subst t
    have hh := h (l ++ d::a) b r (by simp)
    have he := headJoins (e:=d) (w:=r ++ l) (d:=b) (by
      intro x s hq
      apply hh x (s ++ (a ++ [b]))
      rw [← List.cons_append, ← hq]
      simp)
    cases r <;> exact he
  · apply path_iff.mpr
    intro a b r eq
    subst l
    have hh := h a b (r ++ d::t) (by simp)
    cases r with
    | nil => exact hh d _ rfl
    | cons x s => exact hh x _ rfl

theorem split_last (h : w ≠ []) : ∃ m a, w = m ++ [a] := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    by_cases h' : w = []
    · exact ⟨[],a,by simp [h']⟩
    obtain ⟨m,x,hx⟩ := ih h'
    exact ⟨a::m,x,by simp [hx]⟩

theorem rotate_odd (U : UniverseOf α) (s : Corner → List α) :
    odd U ((l ++ d::t).flatMap s) = odd U ((d::(t ++ l)).flatMap s) := by
  rw [← List.cons_append, List.flatMap_append, List.flatMap_append]
  unfold odd
  congr 1
  funext k
  rw [List.count_append, List.count_append, Nat.add_comm]

theorem rotate_length : (l ++ d::t).length = (d::(t ++ l)).length := by
  simp; omega

theorem rotate_all {P : Corner → Prop} :
    (∀ x ∈ l ++ d::t, P x) ↔ (∀ x ∈ d::(t ++ l), P x) := by
  simp only [List.mem_append, List.mem_cons]
  constructor
  · exact fun h x h' => h x (by rcases h' with h'|h'|h' <;> simp [h'])
  · exact fun h x h' => h x (by rcases h' with h'|h'|h' <;> simp [h'])

theorem propagate {P : Point → Prop}
    (p : Path e w)
    (h : ∀ a ∈ w, P a.p → P a.v)
    (start : P (w.headD e).p) : ∀ a ∈ w, P a.v := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have v : P a.v := h a (by simp) start
    have h' : P (w.headD e).p := p.1.1 ▸ v
    simp only [List.forall_mem_cons] at h ⊢
    exact ⟨v,ih p.2 h.2 h'⟩

theorem propagate_cyc {P : Point → Prop} (hw : cyc w)
    (h : ∀ a ∈ w, P a.p → P a.v)
    (hd : d ∈ w) (start : P d.v) : ∀ a ∈ w, P a.v := by
  obtain ⟨l,t,rfl⟩ := List.append_of_mem hd
  have p := cut_path hw (l:=l) (d:=d) (t:=t)
  rw [rotate_all] at h ⊢
  simp only [List.forall_mem_cons] at h ⊢
  exact ⟨start,propagate p.2 h.2 (p.1.1 ▸ start)⟩

theorem adj_wall (hc : 3 ≤ C) {a b : Point} (st : Step a b)
    (ha : Wall C a.z) (hb : Wall C b.z) : a.z=b.z := by
  unfold Wall at ha hb
  unfold Step close at st
  omega

omit [DecidableEq α] in
theorem side_no_cap (d : Corner) (h : ¬ Wall C d.v.z)
    (B : Nat) (row col side : Nat → Nat → α) :
    stamps B C row col side d =
      if onSide B C d.p d.v d.q then [side d.v.y d.v.z] else [] := by
  simp only [stamps, if_neg (show ¬ ((d.v.z = 0 ∨ d.v.z+1=C) ∧
    d.p.z=d.v.z ∧ d.v.z=d.q.z) from fun hi => h hi.1)]

omit [DecidableEq α] in
theorem no_cap_len (B : Nat) (row col side : Nat → Nat → α)
    (h : ∀ d ∈ w, ¬ Wall C d.v.z) :
    (w.flatMap (stamps B C row col side)).length ≤ w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.forall_mem_cons] at h
    have hi := ih h.2
    rw [List.flatMap_cons, side_no_cap a h.1, List.length_append, List.length_cons]
    split <;> simp only [List.length_cons, List.length_nil] <;> omega

theorem step_z {a b : Point} (st : Step a b) (hz : a.z ≠ b.z) :
    a.x=b.x ∧ a.y=b.y ∧ close a.z b.z := by
  unfold Step at st
  rcases st with h|h|h
  · exact (hz h.2.2).elim
  · exact (hz h.2.2).elim
  · exact ⟨h.2.1,h.2.2,h.1⟩

theorem step_y {a b : Point} (st : Step a b) (hy : a.y ≠ b.y) :
    a.x=b.x ∧ a.z=b.z ∧ close a.y b.y := by
  unfold Step at st
  rcases st with h|h|h
  · exact (hy h.2.1).elim
  · exact ⟨h.2.1,h.2.2,h.1⟩
  · exact (hy h.2.2).elim

theorem same_point {a b : Point} (x : a.x=b.x) (y : a.y=b.y) (z : a.z=b.z) : a=b := by
  cases a; cases b; simp_all

theorem noBounce_z (g : good A B C d) (hv : d.p.z ≠ d.v.z) :
    d.p.z ≠ d.q.z := by
  obtain ⟨_,_,_,s,t,ne⟩ := g
  intro e
  obtain ⟨x,y,_⟩ := step_z s hv
  obtain ⟨x',y',_⟩ := step_z t (by omega)
  exact ne (same_point (x.trans x') (y.trans y') e)

theorem noBounce_y (g : good A B C d) (hv : d.p.y ≠ d.v.y) :
    d.p.y ≠ d.q.y := by
  obtain ⟨_,_,_,s,t,ne⟩ := g
  intro e
  obtain ⟨x,z,_⟩ := step_y s hv
  obtain ⟨x',z',_⟩ := step_y t (by omega)
  exact ne (same_point (x.trans x') e (z.trans z'))

section Side
variable (B : Nat) (row col side : Nat → Nat → α)

omit [DecidableEq α] in
theorem y_skip (h : ¬ Wall C d.v.z)
    (hy : d.p.y ≠ d.v.y ∨ d.v.y ≠ d.q.y) :
    stamps B C row col side d = [] := by
  rw [side_no_cap d h]
  unfold onSide
  simp only [decide_eq_true_eq]
  split
  · next g => exact (by rcases hy with a|a <;> exfalso <;> omega)
  · rfl

omit [DecidableEq α] in
/-- Two consecutive visits are unstamped wherever the y coordinate changes. -/
theorem y_change (p : Path e w) (h : ∀ d ∈ w, ¬ Wall C d.v.z)
    (non : w ≠ [])
    (change : (w.headD e).v.y ≠ e.p.y) :
    (w.flatMap (stamps B C row col side)).length + 2 ≤ w.length := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    simp only [List.headD_cons] at change
    simp only [List.forall_mem_cons] at h
    cases w with
    | nil => exact (change (congrArg Point.y p.1.1)).elim
    | cons b w =>
      have j : joins a b := p.1
      by_cases he : a.v.y = b.v.y
      · have small := no_cap_len B row col side (w:=[a]) (by simpa using h.1)
        rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_singleton] at small
        have tail := ih p.2 h.2 (by simp) (by simp [← he,change])
        rw [List.flatMap_cons, List.length_append, List.length_cons]
        omega
      simp only [List.forall_mem_cons] at h
      rw [List.flatMap_cons, List.flatMap_cons,
        y_skip B row col side h.1 (Or.inr (by rw [j.2]; exact he)),
        y_skip B row col side h.2.1 (Or.inl (by rw [← j.1]; exact he)),
        List.nil_append,List.nil_append,List.length_cons,List.length_cons]
      have := no_cap_len B row col side h.2.2
      omega

theorem side_turn (U : UniverseOf α)
    (p : Path d (d::w)) (g : ∀ a ∈ d::w, good A B C a)
    (h : ∀ a ∈ d::w, ¬ Wall C a.v.z)
    (len : 4 ≤ (d::w).length)
    (hy : d.p.y ≠ d.v.y) :
    odd U ((d::w).flatMap (stamps B C row col side)) + 4 ≤ (d::w).length := by
  simp only [List.length_cons] at len
  obtain ⟨m,r,hr⟩ := split_last (w:=w) (by intro he; simp [he] at len)
  subst w
  simp only [List.forall_mem_cons,List.forall_mem_append,List.forall_mem_nil, and_true] at g h
  obtain ⟨j,p'⟩ := p
  obtain ⟨pm,pr⟩ := path_app.mp p'
  have step : joins r d := pr.1
  have hy' : r.v.y ≠ r.q.y := by rw [step.1,step.2]; exact hy
  have rne : r.p.y ≠ r.q.y := by
    by_cases hr : r.p.y = r.v.y
    · omega
    exact noBounce_y g.2.2.1 hr
  have dne := noBounce_y g.1 hy
  have h1 : d.q.y ≠ r.p.y := by
    have st := g.1.2.2.2.2.1
    have sr := g.2.2.1.2.2.2.1
    have sp := g.1.2.2.2.1
    rw [step.2] at rne
    rw [step.1] at sr
    unfold Step close at st sr sp
    omega
  have hne : m ≠ [] := by intro he; simp [he] at len
  have eq : (m ++ [r]).headD d = m.headD r := by cases m <;> rfl
  rw [eq] at j
  rw [j.2] at h1
  have hi := y_change B row col side pm h.2.1 hne h1
  rw [List.flatMap_cons,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    y_skip B row col side h.1 (Or.inl hy),y_skip B row col side h.2.2.1 (Or.inr hy'),
    List.nil_append,List.nil_append,List.append_nil,List.length_cons,
    List.length_append,List.length_singleton]
  have := basics U (m.flatMap (stamps B C row col side))
  omega
end Side

def Start (C : Nat) (d : Corner) := Wall C d.v.z ∧ ¬ Wall C d.p.z

/-- The coordinate at depth k from the cap whose coordinate is z.
    Only k=1,2 are used. -/
def depth (z k : Nat) := if z=0 then k else z-k

theorem outside_depth {x y : Point} (st : Step x y ∨ Step y x)
    (hy : y.z < C) (hz : Wall C x.z) (away : ¬ Wall C y.z) :
    y.z = depth x.z 1 := by
  unfold Step close at st
  unfold Wall at hz away
  unfold depth
  split <;> omega

theorem start_exit (g : good A B C d) (hd : Start C d) :
    d.v.z = d.q.z := by
  obtain ⟨hz,hn⟩ := hd
  have hnz : d.p.z ≠ d.v.z := fun e => hn (by rw [e]; exact hz)
  have diff := noBounce_z g hnz
  obtain ⟨gp,_,gq,s,t,_⟩ := g
  have := gp.2.2
  have := gq.2.2
  unfold Step close at s t
  unfold Wall at hz
  omega

section Gather
variable (row col side : Nat → Nat → α)
omit [DecidableEq α]

theorem near_skip {z : Nat} (hz : Wall C z) (h : ¬ Wall C d.v.z)
    (near : d.v.z = depth z 1) (B : Nat) : stamps B C row col side d = [] := by
  rw [side_no_cap d h]
  unfold onSide
  simp only [decide_eq_true_eq]
  unfold Wall at hz
  unfold depth at near
  split <;> first | rfl | split at near <;> omega

theorem end_skip (B : Nat) (hz : Wall C d.v.z)
    (he : d.p.z ≠ d.v.z ∨ d.v.z ≠ d.q.z) :
    stamps B C row col side d = [] := by
  unfold stamps onSide
  simp only [decide_eq_true_eq]
  unfold Wall at hz
  split
  · omega
  split
  · omega
  · rfl

theorem inner_stamp (B : Nat) {z : Nat} (hz : Wall C z)
    (hp : d.p.z=z) (hv : d.v.z=z) (hq : d.q.z=z) :
    stamps B C row col side d = [row z d.v.y, col z d.v.x] := by
  unfold Wall at hz
  simp [stamps,hp,hv,hq,hz]

-- The order of the pair in stamps is row then column.
def rowPairs (row col : Nat → Nat → α) (z : Nat) (i : List Point) :=
  i.map fun a => (row z a.y, col z a.x)

theorem linked_rows (z : Nat) (i : List Point) (h : Steps i) :
    Linked (rowPairs row col z i) := by
  induction i with
  | nil => trivial
  | cons a i ih =>
    cases i with
    | nil => trivial
    | cons b i =>
      have st : Step a b := h.1
      have he : a.y=b.y ∨ a.x=b.x := by unfold Step at st; omega
      exact ⟨he.imp (congrArg (row z)) (congrArg (col z)),ih h.2⟩

/-- Consume the remainder of a cap run and the first outside corner.
    The auxiliary assertion on the first internal point allows prepending
    one more step even when the list of internal points may be empty. -/
theorem gather_aux {z : Nat} (hc : 3 ≤ C) (endStart : Start C e)
    (g : ∀ a ∈ w, good A B C a) (p : Path e w)
    (hz : Wall C z) (hp : (w.headD e).p.z=z) (hv : (w.headD e).v.z=z) :
    ∃ (i : List Point) (x : Corner) (r : List Corner),
      w.length = i.length + 2 + r.length ∧
      (∀ b t, i = b::t → b = (w.headD e).v) ∧
      Steps i ∧ Path e (x::r) ∧ (∀ a ∈ x::r, good A B C a) ∧
      (¬ Wall C x.v.z) ∧ x.p.z=z ∧
      w.flatMap (stamps B C row col side) =
        marks (rowPairs row col z i) ++ r.flatMap (stamps B C row col side) := by
  induction w with
  | nil =>
    have he : e.p.z=z := hp
    exact (endStart.2 (by rw [he]; exact hz)).elim
  | cons a w ih =>
    simp only [List.headD_cons] at hp hv ⊢
    simp only [List.forall_mem_cons] at g
    have hh : (w.headD e).p.z = z := by rw [← p.1.1,hv]
    have ha : Wall C a.v.z := by rw [hv]; exact hz
    by_cases hq : Wall C a.q.z
    · have step := g.1.2.2.2.2.1
      have he : a.q.z=z := (adj_wall hc step ha hq).symm.trans hv
      have hx : (w.headD e).v.z=z := by rw [← p.1.2,he]
      obtain ⟨i,x,r,len,head,si,pr,gr,xn,xp,eq⟩ := ih g.2 p.2 hh hx
      refine ⟨a.v::i,x,r,by simp only [List.length_cons]; omega,?_,?_,pr,gr,xn,xp,?_⟩
      · intro b t h; exact (List.cons.inj h).1.symm
      · cases i with
        | nil => trivial
        | cons b i =>
          have hstep : Step a.v b := by rw [head b i rfl,← p.1.2]; exact step
          exact ⟨hstep,si⟩
      · rw [List.flatMap_cons,inner_stamp row col side B hz hp hv he,eq]
        rfl
    · cases w with
      | nil => exact (endStart.2 (by rw [show e.p.z=z from hh];exact hz)).elim
      | cons x r =>
        have j : joins a x := p.1
        have xn : ¬ Wall C x.v.z := by rw [← j.2];exact hq
        have hp' : x.p.z=z := hh
        have gx := g.2 x (by simp)
        have near := outside_depth (Or.inl gx.2.2.2.1) gx.2.1.2.2
          (by rw [hp']; exact hz) xn
        rw [hp'] at near
        have aq : a.v.z ≠ a.q.z := fun eq => hq (by rw [← eq]; exact ha)
        refine ⟨[],x,r,by simp;omega,by simp,by trivial,p.2,g.2,xn,hp',?_⟩
        rw [List.flatMap_cons,List.flatMap_cons,end_skip row col side B ha (Or.inr aq),
          near_skip row col side hz xn near B]
        rfl

theorem gather (hc : 3 ≤ C) (endStart : Start C e)
    (g : ∀ a ∈ d::w, good A B C a) (p : Path e (d::w)) (start : Start C d) :
    ∃ (i : List Point) (x : Corner) (r : List Corner),
      (d::w).length = i.length + 3 + r.length ∧
      Steps i ∧ Path e (x::r) ∧ (∀ a ∈ x::r, good A B C a) ∧
      (¬ Wall C x.v.z) ∧ x.p.z=d.v.z ∧
      (d::w).flatMap (stamps B C row col side) =
        marks (rowPairs row col d.v.z i) ++ r.flatMap (stamps B C row col side) := by
  simp only [List.forall_mem_cons] at g
  have he := start_exit g.1 start
  obtain ⟨i,x,r,len,_,si,pr,gr,xn,xp,eq⟩ :=
    gather_aux row col side hc endStart g.2 p.2 start.1
      (by rw [← p.1.1]) (by rw [← p.1.2,he])
  have ne : d.p.z ≠ d.v.z := fun h => start.2 (by rw [h]; exact start.1)
  refine ⟨i,x,r,by simp only [List.length_cons];omega,si,pr,gr,xn,xp,?_⟩
  rw [List.flatMap_cons,end_skip row col side B start.1 (Or.inl ne),List.nil_append,eq]
end Gather

section Suffix
variable (U : UniverseOf α) (row col side : Nat → Nat → α)

/-- A suffix ending just before a cap entry cannot overspend its length.
    Visiting any cap in the suffix saves two. We keep the stronger conclusion
    for use when a face has several cap runs. -/
theorem suffix (hc : 3 ≤ C) (endStart : Start C e)
    (k : Nat) (w : List Corner) (len : w.length ≤ k)
    (g : ∀ a ∈ w, good A B C a) (p : Path e w)
    (away : ¬ Wall C (w.headD e).p.z) :
    odd U (w.flatMap (stamps B C row col side)) ≤ w.length ∧
    ((∃ a ∈ w, Wall C a.v.z) →
      odd U (w.flatMap (stamps B C row col side)) + 2 ≤ w.length) := by
  induction k generalizing w with
  | zero =>
    have he : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    have := basics U []
    simp only [List.flatMap_nil,List.length_nil] at *
    exact ⟨by omega,by simp⟩
  | succ k ih =>
    cases w with
    | nil =>
      have := basics U []
      simp only [List.flatMap_nil,List.length_nil] at *
      exact ⟨by omega,by simp⟩
    | cons a w =>
      by_cases hcap : Wall C a.v.z
      · obtain ⟨i,x,r,hlen,si,pr,gr,hx,_,eq⟩ :=
          gather row col side hc endStart g p ⟨hcap,away⟩
        have ha : ¬ Wall C (r.headD e).p.z := by rw [← pr.1.1];exact hx
        have hr := (ih r (by omega) (fun b hb => gr b (List.mem_cons_of_mem _ hb)) pr.2 ha).1
        have hmarks := run_bound U _ (linked_rows row col a.v.z i si)
        have lm : (rowPairs row col a.v.z i).length=i.length := by simp [rowPairs]
        have b := basics U (marks (rowPairs row col a.v.z i))
        have h := odd_append U (marks (rowPairs row col a.v.z i))
          (r.flatMap (stamps B C row col side))
        rw [eq]
        exact ⟨by omega,fun _ => by omega⟩
      · have ha : ¬ Wall C (w.headD e).p.z := by rw [← p.1.1];exact hcap
        simp only [List.length_cons] at len
        have hr := ih w (by omega) (fun b hb => g b (List.mem_cons_of_mem _ hb)) p.2 ha
        have small := no_cap_len B row col side (w:=[a]) (by simpa using hcap)
        rw [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_singleton] at small
        have b := basics U (stamps B C row col side a)
        have h := odd_append U (stamps B C row col side a) (w.flatMap (stamps B C row col side))
        rw [List.flatMap_cons,List.length_cons]
        constructor
        · omega
        · rintro ⟨x,hx,hz⟩
          have xt : x ∈ w := (List.mem_cons.mp hx).resolve_left (fun he => hcap (he ▸ hz))
          have := hr.2 ⟨x,xt,hz⟩
          omega
end Suffix

section Gap
variable (row col side : Nat → Nat → α)
omit [DecidableEq α]

theorem full_gap (away : ∀ a ∈ w, ¬ Wall C a.v.z)
    (len : (w.flatMap (stamps B C row col side)).length = w.length) :
    ∀ a ∈ w, onSide B C a.p a.v a.q = true := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.forall_mem_cons] at away ⊢
    rw [List.flatMap_cons,List.length_append,List.length_cons,
      side_no_cap a away.1] at len
    have hi := no_cap_len B row col side away.2
    split at len
    · next he =>
      rw [List.length_singleton] at len
      exact ⟨he,ih away.2 (by omega)⟩
    · rw [List.length_nil] at len;omega

theorem side_emit (hs : onSide B C d.p d.v d.q = true) :
    stamps B C row col side d = [side d.v.y d.v.z] := by
  have hs' := hs
  simp only [onSide,decide_eq_true_eq] at hs'
  have away : ¬ Wall C d.v.z := by unfold Wall;omega
  rw [side_no_cap d away,if_pos hs]

theorem near_deep {z : Nat} {x y : Point} (hz : Wall C z)
    (near : x.z=depth z 1) (st : Step x y ∨ Step y x)
    (deep : 2 ≤ y.z ∧ y.z+3 ≤ C) :
    y.z = depth z 2 ∧ x.z ≠ y.z := by
  unfold Step close at st
  unfold Wall at hz
  unfold depth at near ⊢
  split at near <;> split <;> omega

theorem full_last {z : Nat} (hz : Wall C z) (last : e.v.z=depth z 1)
    (g : ∀ a ∈ d::w, good A B C a) (p : Path e (d::w))
    (full : ∀ a ∈ d::w, onSide B C a.p a.v a.q = true) :
    ∃ u, (d::w).flatMap (stamps B C row col side) =
      u ++ [side d.v.y (depth z 2)] := by
  induction w generalizing d with
  | nil =>
    have gd := g d (by simp)
    have hd := full d (by simp)
    rw [List.flatMap_cons,List.flatMap_nil,side_emit row col side hd,List.append_nil]
    simp only [onSide,decide_eq_true_eq] at hd
    have eq : d.q.z=depth z 1 := by rw [show d.q=e.v from p.1.2,last]
    have he := (near_deep hz eq (Or.inr gd.2.2.2.2.1) ⟨hd.2.1,hd.2.2.1⟩).1
    exact ⟨[], by rw [he];rfl⟩
  | cons a w ih =>
    rw [List.forall_mem_cons] at g full
    obtain ⟨u,hu⟩ := ih g.2 p.2 full.2
    rw [List.flatMap_cons,side_emit row col side full.1,hu]
    have hs := full.1
    simp only [onSide,decide_eq_true_eq] at hs
    have he : d.v.y=a.v.y := by rw [hs.2.2.2.2,show d.q=a.v from p.1.2]
    exact ⟨side d.v.y d.v.z::u,by rw [he];rfl⟩


/-- The first outside corner x was already consumed by gather. If the rest
    contains no cap, this gap must return to the very same end of the box. -/
theorem lone_gap {x : Corner} (hd : Start C d) (gd : good A B C d)
    (p : Path d (x::w)) (g : ∀ a ∈ x::w, good A B C a)
    (hn : ¬ Wall C x.v.z) (xp : x.p.z=d.v.z)
    (away : ∀ a ∈ w, ¬ Wall C a.v.z) :
    SingleGap (w.length+1) (w.flatMap (stamps B C row col side)) := by
  rw [List.forall_mem_cons] at g
  have hx : Wall C x.p.z := by rw [xp];exact hd.1
  have nx := outside_depth (Or.inl g.1.2.2.2.1) g.1.2.1.2.2 hx hn
  rw [xp] at nx
  have hne : w ≠ [] := by
    intro eq
    subst w
    have neq : x.p.z ≠ x.v.z := fun he => hn (by rw [← he]; exact hx)
    exact noBounce_z g.1 neq (by rw [show x.q=d.v from p.1.2,xp])
  obtain ⟨m,r,rfl⟩ := split_last hne
  obtain ⟨j,pr⟩ := p
  obtain ⟨pm,pe⟩ := path_app.mp pr
  change Path r m at pm
  rw [List.forall_mem_append] at away
  have nr : r.v.z = depth d.v.z 1 := by
    rw [show r.v=d.p from pe.1.1]
    exact outside_depth (Or.inr gd.2.2.2.1) gd.1.2.2 hd.1 hd.2
  have skip := near_skip row col side hd.1 (away.2 r (by simp)) nr B
  rw [List.flatMap_append,List.flatMap_cons,skip,List.flatMap_nil,List.nil_append,
    List.append_nil,List.length_append,List.length_singleton]
  have gm : ∀ a ∈ m, good A B C a := (List.forall_mem_append.mp g.2).1
  by_cases len : (m.flatMap (stamps B C row col side)).length = m.length
  · have hf := full_gap row col side away.1 len
    cases m with
    | nil => exact SingleGap.two
    | cons a t =>
      have ga := gm a (by simp)
      have hs := hf a (by simp)
      have ha := hs
      simp only [onSide,decide_eq_true_eq] at ha
      have npa : a.p.z = depth d.v.z 1 := by rw [← show x.v = a.p from j.1,nx]
      obtain ⟨eqz,ne⟩ := near_deep hd.1 npa (Or.inl ga.2.2.2.1) ⟨ha.2.1,ha.2.2.1⟩
      cases t with
      | nil =>
        exact (noBounce_z ga ne (by rw [show a.q=r.v from pm.1.2,nr,npa])).elim
      | cons b t =>
        rw [List.forall_mem_cons] at gm hf
        obtain ⟨u,hu⟩ := full_last row col side hd.1 nr gm.2 pm.2 hf.2
        have ey : a.v.y = b.v.y := by rw [ha.2.2.2.2,show a.q=b.v from pm.1.2]
        have word : (a::b::t).flatMap (stamps B C row col side) =
            side a.v.y (depth d.v.z 2) :: (u ++ [side a.v.y (depth d.v.z 2)]) := by
          rw [List.flatMap_cons,side_emit row col side hs,hu,eqz,← ey]
          rfl
        rw [word,List.length_cons,List.length_append,List.length_singleton] at len
        rw [word,show (a::b::t).length + 1 + 1 = u.length + 4 by omega]
        exact SingleGap.back _ _
  · have := no_cap_len B row col side away.1
    exact SingleGap.miss (by omega)
end Gap

theorem cap_start (U : UniverseOf α) (row col side : Nat → Nat → α)
    (hc : 3 ≤ C) (p : Path d (d::w))
    (g : ∀ a ∈ d::w, good A B C a) (hd : Start C d)
    (even : (d::w).length % 2 = 0) :
    odd U ((d::w).flatMap (stamps B C row col side)) + 4 ≤ (d::w).length := by
  obtain ⟨i,x,r,len,si,pr,gr,hx,xp,eq⟩ := gather row col side hc hd g p hd
  have li : (rowPairs row col d.v.z i).length = i.length := by simp [rowPairs]
  have linked := linked_rows row col d.v.z i si
  rw [eq]
  by_cases again : ∃ a ∈ r, Wall C a.v.z
  · have away : ¬ Wall C (r.headD d).p.z := by rw [← pr.1.1];exact hx
    have rr := (suffix U row col side hc hd r.length r (Nat.le_refl _)
      (fun a h => gr a (List.mem_cons_of_mem _ h)) pr.2 away).2 again
    have h := odd_append U (marks (rowPairs row col d.v.z i)) (r.flatMap (stamps B C row col side))
    have hm := run_bound U _ linked
    have b := basics U (marks (rowPairs row col d.v.z i))
    omega
  · have away : ∀ a ∈ r, ¬ Wall C a.v.z := fun a h hz => again ⟨a,h,hz⟩
    have hg := lone_gap row col side hd (g d (by simp)) pr gr hx xp away
    have h := one_run U _ _ linked hg (by omega)
    omega

omit [DecidableEq α] in
theorem no_marks (row col side : Nat → Nat → α)
    (noz : ∀ a ∈ w, ¬ Wall C a.v.z)
    (noy : ∀ a ∈ w, ¬ Wall B a.v.y) :
    w.flatMap (stamps B C row col side) = [] := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.forall_mem_cons] at noz noy
    rw [List.flatMap_cons,side_no_cap a noz.1,ih noz.2 noy.2]
    have hy := noy.1
    unfold Wall at hy
    simp [onSide,hy]

end FaceLocal

open FaceLocal in
/-- Any actual cyclic, nonbacktracking facial walk, with no hypothesis on
    distinctness of its vertices or of its edges. Labels may even coincide. -/
theorem actual_local {α : Type} [DecidableEq α] (U : UniverseOf α)
    (row col side : Nat → Nat → α) (A B C : Nat) (hc : 3 ≤ C)
    (w : List Corner) (hw : FaceOK A B C w) :
    odd U (w.flatMap (stamps B C row col side)) + 4 ≤ w.length := by
  by_cases entry : ∃ d ∈ w, Start C d
  · obtain ⟨d,hd,start⟩ := entry
    obtain ⟨l,t,rfl⟩ := List.append_of_mem hd
    obtain ⟨g,cy,_,even⟩ := hw
    rw [rotate_odd,rotate_length]
    rw [rotate_length] at even
    exact cap_start U row col side hc (cut_path cy) (rotate_all.mp g) start even
  by_cases hit : ∃ d ∈ w, Wall C d.v.z
  · obtain ⟨d,hd,hz⟩ := hit
    have allz : ∀ a ∈ w, Wall C a.v.z := by
      intro a ha
      apply Classical.byContradiction
      intro h
      have none := propagate_cyc (P:=fun q => ¬ Wall C q.z) hw.2.1
        (fun x hx h₁ h₂ => entry ⟨x,hx,h₂,h₁⟩) ha h
      exact none d hd hz
    have same : ∀ a ∈ w, a.v.z=d.v.z := by
      apply propagate_cyc (P:=fun q => q.z=d.v.z) hw.2.1 _ hd rfl
      intro a ha hp
      have hp' : Wall C a.p.z := by rw [hp];exact hz
      exact (adj_wall hc (hw.1 a ha).2.2.2.1 hp' (allz a ha)).symm.trans hp
    exact cap_planar U row col side A B C hc w hw d.v.z same hz
  have away : ∀ a ∈ w, ¬ Wall C a.v.z := fun a ha h => hit ⟨a,ha,h⟩
  by_cases turn : ∃ d ∈ w, d.p.y ≠ d.v.y
  · obtain ⟨d,hd,hy⟩ := turn
    obtain ⟨l,t,rfl⟩ := List.append_of_mem hd
    obtain ⟨g,cy,len,_⟩ := hw
    rw [rotate_odd,rotate_length]
    rw [rotate_length] at len
    exact side_turn B row col side U (cut_path cy)
      (rotate_all.mp g) (rotate_all.mp away) len hy
  by_cases sideHit : ∃ d ∈ w, Wall B d.v.y
  · obtain ⟨d,hd,hy⟩ := sideHit
    have same : ∀ a ∈ w, a.v.y=d.v.y := by
      apply propagate_cyc (P:=fun q => q.y=d.v.y) hw.2.1 _ hd rfl
      intro a ha hp
      have he : a.p.y = a.v.y := Classical.byContradiction (fun hn => turn ⟨a,ha,hn⟩)
      exact he.symm.trans hp
    exact side_planar U row col side A B C hc w hw d.v.y same hy
      (fun a ha => ⟨fun he => away a ha (Or.inl he),fun he => away a ha (Or.inr he)⟩)
  rw [no_marks row col side away (fun a ha hy => sideHit ⟨a,ha,hy⟩)]
  have h := basics U []
  have := hw.2.2.1
  simp only [List.length_nil] at h
  omega

#print axioms actual_local
end GridGenus


