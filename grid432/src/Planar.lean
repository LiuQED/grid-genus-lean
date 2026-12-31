import Geometry

/-!
The planar estimate from a cyclic list of actual corners. Labels at distinct
levels may coincide, and whole levels may be omitted. We first count distinct
coordinate values, then prove that such relabelling can only lower the score.
-/

namespace GridGenus
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Plane

variable {α β : Type} [DecidableEq α] [DecidableEq β]

private def levels (n : Nat) : UniverseOf (Fin (n+1)) where
  keys := List.finRange (n+1)
  uniq := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij he
    rw [List.getElem_finRange, List.getElem_finRange] at he
    exact Nat.ne_of_lt hij (congrArg Fin.val he)
  all := by
    intro x
    apply List.mem_iff_getElem.mpr
    refine ⟨x.val, by simp, ?_⟩
    rw [List.getElem_finRange]
    rfl

private def code (n t : Nat) : Fin (n+1) :=
  ⟨min t n, Nat.lt_succ_of_le (Nat.min_le_right ..)⟩

private theorem value {n t : Nat} (h : t ≤ n) : (code n t).val = t :=
  Nat.min_eq_left h

private theorem odd_fresh (U : UniverseOf α) (a : α) (w : List α) (ha : a ∉ w) :
    odd U (a :: w) = 1 + odd U w := by
  have eq : (fun k => (a :: w).count k % 2) =
      fun k => (if a = k then 1 else 0) + w.count k % 2 := by
    funext k
    by_cases h : a = k
    · subst k
      simp [List.count_eq_zero.mpr ha]
    · simp [h]
  unfold odd
  rw [eq, distribute, totalIndicator _ _ U.uniq, if_pos (U.all a)]

private theorem odd_cancel (U : UniverseOf α) (x a b : List α) :
    odd U (x ++ (a ++ (x ++ b))) = odd U (a ++ b) := by
  have eq : (fun k => (x ++ (a ++ (x ++ b))).count k % 2) =
      fun k => (a ++ b).count k % 2 := by
    funext k
    simp only [List.count_append]
    omega
  unfold odd
  rw [eq]

/-- Erasing whole classes or merging their names cannot increase odd support. -/
theorem relabel (U : UniverseOf α) (V : UniverseOf β) (f : β → List α)
    (hf : ∀ k, (f k).length ≤ 1) (w : List β) :
    odd U (w.flatMap f) ≤ odd V w := by
  cases w with
  | nil =>
    have h := basics U []
    simp only [List.length_nil] at h
    rw [List.flatMap_nil]
    omega
  | cons a t =>
    by_cases e : a ∈ t
    · obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp e
      have b := relabel U V f hf (l ++ r)
      rw [List.flatMap_append] at b
      rw [List.flatMap_cons, List.flatMap_append, List.flatMap_cons, odd_cancel]
      have c := odd_cancel V [a] l r
      rw [← c] at b
      exact b
    · have b := relabel U V f hf t
      have h := odd_append U (f a) (t.flatMap f)
      have bound := basics U (f a)
      have size := hf a
      rw [List.flatMap_cons, odd_fresh V a t e]
      omega
termination_by w.length
decreasing_by all_goals subst_vars; simp <;> omega

private theorem used_subset (U : UniverseOf α) {v w : List α}
    (h : ∀ k, k ∈ v → k ∈ w) : used U v ≤ used U w := by
  unfold used
  generalize U.keys = ks
  induction ks with
  | nil => exact Nat.le_refl _
  | cons k t ih =>
    simp only [foldSum, List.map_cons, List.sum_cons, List.count_eq_zero] at *
    by_cases hv : k ∈ v
    · rw [if_neg (show ¬¬ k ∈ v from fun hn => hn hv),
          if_neg (show ¬¬ k ∈ w from fun hn => hn (h k hv))]
      omega
    · rw [if_pos hv]
      split <;> omega

private theorem used_pair (U : UniverseOf α) {a b : α} {w : List α}
    (ha : a ∈ w) (hb : b ∈ w) (hne : a ≠ b) : 2 ≤ used U w := by
  have h : used U [a,b] ≤ used U w := used_subset U (by simp [ha,hb])
  rw [used_cons, used_cons] at h
  simp only [List.mem_singleton, hne, List.not_mem_nil, if_false] at h
  omega

private theorem used_three (U : UniverseOf α) {a b c : α} {w : List α}
    (ha : a ∈ w) (hb : b ∈ w) (hc : c ∈ w)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : 3 ≤ used U w := by
  have h : used U [a,b,c] ≤ used U w := used_subset U (by simp [ha,hb,hc])
  rw [used_cons, used_cons, used_cons] at h
  simp [hab,hbc,hac] at h
  omega

omit [DecidableEq α] in
/-- The outgoing edges, in order, are the incoming edges shifted one place. -/
private theorem shift (f : Point → Point → α) {z : Corner} {t : List Corner}
    (h : cyc (z :: t)) (l : List Corner) (d : Corner) (r : List Corner)
    (he : z :: t = l ++ d :: r) :
    (d::r).map (fun a => f a.v a.q) = (r ++ [z]).map (fun a => f a.p a.v) := by
  induction r generalizing l d with
  | nil =>
    have e := h l d [] he z t he.symm
    simp [e.1,e.2]
  | cons a r ih =>
    have e := h l d (a::r) he a (r ++ l ++ [d]) rfl
    have ht := ih (l ++ [d]) a (by simpa using he)
    simp only [List.map_cons, List.cons_append, ht, e.1, e.2]

omit [DecidableEq α] in
private theorem edge_perm (f : Point → Point → α) {w : List Corner} (h : cyc w) :
    (w.map (fun d => f d.v d.q)).Perm (w.map (fun d => f d.p d.v)) := by
  cases w with
  | nil => exact List.Perm.refl _
  | cons a r =>
    rw [shift f h [] a r rfl, List.map_append]
    exact List.perm_append_comm

private theorem neighbours {w : List Corner} (h : cyc w) {d : Corner} (hd : d ∈ w) :
    d.p ∈ w.map Corner.v ∧ d.q ∈ w.map Corner.v := by
  constructor
  · exact (edge_perm (fun a _ => a) h).mem_iff.mpr (List.mem_map_of_mem hd)
  · exact (edge_perm (fun _ b => b) h).mem_iff.mp (List.mem_map_of_mem hd)

theorem all_coords (f : Point → Nat) {w : List Corner} (h : cyc w)
    {c : Nat} (ha : ∀ d ∈ w, f d.v = c) {d : Corner} (hd : d ∈ w) :
    f d.p = c ∧ f d.q = c := by
  obtain ⟨p,q⟩ := neighbours h hd
  obtain ⟨a,ha',ea⟩ := List.mem_map.mp p
  obtain ⟨b,hb',eb⟩ := List.mem_map.mp q
  rw [← ea, ← eb]
  exact ⟨ha a ha', ha b hb'⟩

private def AxisStep (x y : Point → Nat) (a b : Point) : Prop :=
  (close (x a) (x b) ∧ y a = y b) ∨ (x a = x b ∧ close (y a) (y b))

private def Turn (x y : Point → Nat) (d : Corner) : Prop :=
  AxisStep x y d.p d.v ∧ AxisStep x y d.v d.q ∧
    (x d.p ≠ x d.q ∨ y d.p ≠ y d.q)

private theorem swap {x y : Point → Nat} {d : Corner} (h : Turn x y d) :
    Turn y x d := by
  unfold Turn AxisStep at *
  exact ⟨h.1.symm.imp And.symm And.symm, h.2.1.symm.imp And.symm And.symm, h.2.2.symm⟩

private def track (n : Nat) (x : Point → Nat) (d : Corner) := code n (x d.v)

private theorem code_ne {n a b : Nat} (ha : a ≤ n) (hb : b ≤ n) (h : a ≠ b) :
    code n a ≠ code n b := by
  intro e
  have t := congrArg Fin.val e
  rw [value ha, value hb] at t
  exact h t

private def cut (x : Point → Nat) (k : Nat) (a b : Point) : Bool :=
  decide (x a + x b < 2*k)

private theorem cut_agree {x y : Point → Nat} {d : Corner} {k : Nat}
    (h : Turn x y d) (hne : x d.v ≠ k) :
    cut x k d.p d.v = cut x k d.v d.q := by
  unfold Turn AxisStep close at h
  rw [Bool.eq_iff_iff]
  simp only [cut, decide_eq_true_eq]
  omega

private theorem cut_differ {x y : Point → Nat} {d : Corner}
    (h : Turn x y d) (hp : x d.p ≠ x d.v) (hq : x d.q ≠ x d.v) :
    cut x (x d.v) d.p d.v ≠ cut x (x d.v) d.v d.q := by
  unfold Turn AxisStep close at h
  unfold Ne
  rw [Bool.eq_iff_iff]
  simp only [cut, decide_eq_true_eq]
  omega

private theorem unique_centre {l r : List Corner} {d : Corner}
    {x : Point → Nat} (h : ∀ a ∈ l ++ r, x a.v ≠ x d.v)
    {p : Point} (hp : p ∈ (l ++ d :: r).map Corner.v)
    (he : x p = x d.v) : p = d.v := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
  simp only [List.mem_append, List.mem_cons] at ha
  rcases ha with hl | rfl | hr
  · exact False.elim (h a (by simp [hl]) he)
  · rfl
  · exact False.elim (h a (by simp [hr]) he)

/-- A unique visit would cross the cut through this level exactly once.
The counts of incoming and outgoing edges below the cut are identical. -/
private theorem repeated (n : Nat) (x y : Point → Nat) {w : List Corner}
    (hc : cyc w) (ht : ∀ d ∈ w, Turn x y d) :
    Repeated (w.map (track n x)) := by
  intro k hone
  have mem : k ∈ w.map (track n x) := List.count_pos_iff.mp (by omega)
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp mem
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp hd
  have hd : d ∈ l ++ d :: r := by simp
  simp only [List.map_append, List.map_cons, List.count_append, List.count_cons_self] at hone
  have ho : ∀ a ∈ l ++ r, x a.v ≠ x d.v := by
    intro a ha he
    have mem : track n x d ∈ (l ++ r).map (track n x) :=
      List.mem_map.mpr ⟨a,ha,by simp [track,he]⟩
    have := List.count_pos_iff.mpr mem
    rw [List.map_append, List.count_append] at this
    omega
  have td := ht d hd
  obtain ⟨mp,mq⟩ := neighbours hc hd
  have hp : x d.p ≠ x d.v := by
    intro e
    have hy := congrArg y (unique_centre ho mp e)
    have s := td.1
    unfold AxisStep close at s
    omega
  have hq : x d.q ≠ x d.v := by
    intro e
    have hy := congrArg y (unique_centre ho mq e)
    have s := td.2.1
    unfold AxisStep close at s
    omega
  let i := fun a : Corner => cut x (x d.v) a.p a.v
  let o := fun a : Corner => cut x (x d.v) a.v a.q
  have agree : ∀ a ∈ l ++ r, o a = i a := by
    intro a ha
    have hm : a ∈ l ++ d::r := by
      simp only [List.mem_append, List.mem_cons] at ha ⊢
      exact ha.imp id Or.inr
    exact (cut_agree (ht a hm) (ho a ha)).symm
  have el : l.map o = l.map i := List.map_congr_left (fun a ha => agree a (by simp [ha]))
  have er : r.map o = r.map i := List.map_congr_left (fun a ha => agree a (by simp [ha]))
  have count : ((l ++ d::r).map o).count true = ((l ++ d::r).map i).count true :=
    (edge_perm (cut x (x d.v)) hc).count_eq true
  simp only [List.map_append, List.map_cons, List.count_append, el, er,
    List.count_cons, beq_iff_eq] at count
  have ne : i d ≠ o d := cut_differ td hp hq
  cases hi : i d <;> cases he : o d <;> simp [hi,he] at ne count

private theorem appears (x : Point → Nat) {n : Nat} {w : List Corner}
    (hb : ∀ d ∈ w, x d.v ≤ n) {p : Point} (hp : p ∈ w.map Corner.v) :
    x p ≤ n ∧ code n (x p) ∈ w.map (track n x) := by
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hp
  exact ⟨hb d hd,List.mem_map.mpr ⟨d,hd,rfl⟩⟩

private theorem peak (y : Point → Nat) {w : List Corner} (hw : 4 ≤ w.length) :
    ∃ d ∈ w, ∀ p ∈ w.map Corner.v, y p ≤ y d.v := by
  cases e : (w.map (fun d => y d.v)).max? with
  | none =>
    have h := List.map_eq_nil_iff.mp (List.max?_eq_none_iff.mp e)
    simp [h] at hw
  | some t =>
    obtain ⟨hm,hl⟩ := List.max?_eq_some_iff'.mp e
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hm
    refine ⟨d,hd,?_⟩
    intro p hp
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    exact hl _ (List.mem_map_of_mem ha)

/-- At a highest y vertex at least one edge must change x. -/
private theorem two_levels (n : Nat) (x y : Point → Nat) {w : List Corner}
    (hc : cyc w) (hw : 4 ≤ w.length) (ht : ∀ d ∈ w, Turn x y d)
    (hb : ∀ d ∈ w, x d.v ≤ n) :
    2 ≤ used (levels n) (w.map (track n x)) := by
  obtain ⟨d,hd,hmax⟩ := peak y hw
  obtain ⟨mp,mq⟩ := neighbours hc hd
  have yp := hmax _ mp
  have yq := hmax _ mq
  have h := ht d hd
  unfold Turn AxisStep close at h
  have ne : x d.p ≠ x d.v ∨ x d.v ≠ x d.q := by omega
  obtain ⟨bp,ap⟩ := appears x hb mp
  obtain ⟨bv,av⟩ := appears x hb (List.mem_map_of_mem hd)
  obtain ⟨bq,aq⟩ := appears x hb mq
  rcases ne with e | e
  · exact used_pair _ ap av (code_ne bp bv e)
  · exact used_pair _ av aq (code_ne bv bq e)

private theorem sparse (n : Nat) (x : Point → Nat) {w : List Corner}
    (hc : cyc w) (hb : ∀ d ∈ w, x d.v ≤ n)
    (hs : used (levels n) (w.map (track n x)) ≤ 2) {d : Corner} (hd : d ∈ w) :
    x d.p = x d.v ∨ x d.v = x d.q ∨ x d.p = x d.q := by
  obtain ⟨mp,mq⟩ := neighbours hc hd
  obtain ⟨bp,ap⟩ := appears x hb mp
  obtain ⟨bv,av⟩ := appears x hb (List.mem_map_of_mem hd)
  obtain ⟨bq,aq⟩ := appears x hb mq
  by_cases h₁ : x d.p = x d.v
  · exact Or.inl h₁
  by_cases h₂ : x d.v = x d.q
  · exact Or.inr (Or.inl h₂)
  by_cases h₃ : x d.p = x d.q
  · exact Or.inr (Or.inr h₃)
  have := used_three (levels n) ap av aq
    (code_ne bp bv h₁) (code_ne bv bq h₂) (code_ne bp bq h₃)
  omega

/-- In a two-by-two box a turn with no reversal has to change both coordinates.
In six steps that forces a triangle of unit changes in the first coordinate. -/
private theorem no_triangle (x : Point → Nat) {w : List Corner}
    (hc : cyc w) (hs : w.length = 6)
    (h : ∀ d ∈ w, close (x d.p) (x d.q)) : False := by
  cases w with | nil => simp at hs | cons a w =>
  cases w with | nil => simp at hs | cons b w =>
  cases w with | nil => simp at hs | cons c w =>
  cases w with | nil => simp at hs | cons d w =>
  cases w with | nil => simp at hs | cons e w =>
  cases w with | nil => simp at hs | cons f w =>
  have he : w = [] := List.length_eq_zero_iff.mp (by
    simp only [List.length_cons] at hs
    omega)
  subst w
  have ab := hc [] a [b,c,d,e,f] rfl b [c,d,e,f,a] rfl
  have bc := hc [a] b [c,d,e,f] rfl c [d,e,f,a,b] rfl
  have cd := hc [a,b] c [d,e,f] rfl d [e,f,a,b,c] rfl
  have de := hc [a,b,c] d [e,f] rfl e [f,a,b,c,d] rfl
  have ef := hc [a,b,c,d] e [f] rfl f [a,b,c,d,e] rfl
  have fa := hc [a,b,c,d,e] f [] rfl a [b,c,d,e,f] rfl
  have u := h b (by simp)
  have v := h d (by simp)
  have t := h f (by simp)
  rw [← ab.1, bc.2] at u
  rw [← cd.1, de.2] at v
  rw [← ef.1, fa.2] at t
  unfold close at u v t
  omega

private theorem six (n : Nat) (x y : Point → Nat) {w : List Corner} (hc : cyc w)
    (ht : ∀ d ∈ w, Turn x y d) (bx : ∀ d ∈ w, x d.v ≤ n)
    (by' : ∀ d ∈ w, y d.v ≤ n) (hs : w.length = 6) :
    5 ≤ used (levels n) (w.map (track n x)) + used (levels n) (w.map (track n y)) := by
  have ux := two_levels n x y hc (by omega) ht bx
  have uy := two_levels n y x hc (by omega) (fun d hd => swap (ht d hd)) by'
  by_cases hx : used (levels n) (w.map (track n x)) ≤ 2
  · by_cases hy : used (levels n) (w.map (track n y)) ≤ 2
    · exfalso
      apply no_triangle x hc hs
      intro d hd
      have sx := sparse n x hc bx hx hd
      have sy := sparse n y hc by' hy hd
      have t := ht d hd
      unfold Turn AxisStep close at t
      unfold close
      omega
    · omega
  · omega

omit [DecidableEq α] in
private theorem flat_agree {w : List Corner} {f g : Corner → List α}
    (h : ∀ d ∈ w, f d = g d) : w.flatMap f = w.flatMap g := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a (by simp),
        ih (fun d hd => h d (by simp [hd]))]

private theorem score_map (U : UniverseOf α) (n : Nat) (x : Point → Nat)
    {w : List Corner} (hb : ∀ d ∈ w, x d.v ≤ n)
    (f : Nat → List α) (hf : ∀ k, (f k).length ≤ 1) :
    odd U (w.flatMap fun d => f (x d.v)) ≤ odd (levels n) (w.map (track n x)) := by
  have h := relabel U (levels n) (fun a => f a.val) (fun a => hf a.val) (w.map (track n x))
  rw [List.flatMap_map] at h
  have he : w.flatMap (fun d => f (track n x d).val) = w.flatMap (fun d => f (x d.v)) := by
    apply flat_agree
    intro d hd
    exact congrArg f (value (hb d hd))
  rwa [he] at h

private theorem merge (U : UniverseOf α) (w : List Corner) (f g : Corner → List α) :
    odd U (w.flatMap fun d => f d ++ g d) ≤ odd U (w.flatMap f) + odd U (w.flatMap g) := by
  have he : (fun k => (w.flatMap fun d => f d ++ g d).count k % 2) =
      fun k => (w.flatMap f ++ w.flatMap g).count k % 2 := by
    funext k
    have h : (w.flatMap fun d => f d ++ g d).count k = (w.flatMap f ++ w.flatMap g).count k := by
      induction w with
      | nil => rfl
      | cons d w ih =>
        simp only [List.flatMap_cons,List.count_append] at ih ⊢
        omega
    rw [h]
  have h := odd_append U (w.flatMap f) (w.flatMap g)
  unfold odd at h ⊢
  rwa [he]

private theorem score (U : UniverseOf α) (n : Nat) (x y : Point → Nat)
    {A B C : Nat} {w : List Corner} (hw : FaceOK A B C w)
    (ht : ∀ d ∈ w, Turn x y d) (bx : ∀ d ∈ w, x d.v ≤ n)
    (by' : ∀ d ∈ w, y d.v ≤ n) (f g : Nat → List α)
    (hf : ∀ k, (f k).length ≤ 1) (hg : ∀ k, (g k).length ≤ 1)
    (label : Corner → List α) (hl : ∀ d ∈ w, label d = f (x d.v) ++ g (y d.v)) :
    odd U (w.flatMap label) + 4 ≤ w.length := by
  obtain ⟨_,hc,h4,he⟩ := hw
  rw [flat_agree (g := fun d => f (x d.v) ++ g (y d.v)) hl]
  have h := merge U w (fun d => f (x d.v)) (fun d => g (y d.v))
  have hx := score_map U n x bx f hf
  have hy := score_map U n y by' g hg
  have bx' := basics (levels n) (w.map (track n x))
  have by'' := basics (levels n) (w.map (track n y))
  have rx := repeated_bounds (levels n) _ (repeated n x y hc ht)
  have ry := repeated_bounds (levels n) _ (repeated n y x hc (fun d hd => swap (ht d hd)))
  simp only [List.length_map] at bx' by'' rx ry
  by_cases h6 : w.length = 6
  · have := six n x y hc ht bx by' h6
    omega
  · omega

private theorem point_eq {a b : Point} (hx : a.x = b.x) (hy : a.y = b.y)
    (hz : a.z = b.z) : a = b := by
  cases a
  cases b
  simp_all

private theorem on_cap {A B C : Nat} {d : Corner} (hd : good A B C d)
    {z : Nat} (hp : d.p.z = z) (hv : d.v.z = z) (hq : d.q.z = z) :
    Turn Point.y Point.x d := by
  obtain ⟨_,_,_,s,t,ne⟩ := hd
  unfold Step close at s t
  refine ⟨?_,?_,?_⟩
  · unfold AxisStep close
    omega
  · unfold AxisStep close
    omega
  · by_cases hy : d.p.y = d.q.y
    · exact Or.inr (fun hx => ne (point_eq hx hy (hp.trans hq.symm)))
    · exact Or.inl hy

private theorem on_side {A B C : Nat} {d : Corner} (hd : good A B C d)
    {y : Nat} (hp : d.p.y = y) (hv : d.v.y = y) (hq : d.q.y = y) :
    Turn Point.z Point.x d := by
  obtain ⟨_,_,_,s,t,ne⟩ := hd
  unfold Step close at s t
  refine ⟨?_,?_,?_⟩
  · unfold AxisStep close
    omega
  · unfold AxisStep close
    omega
  · by_cases hz : d.p.z = d.q.z
    · exact Or.inr (fun hx => ne (point_eq hx (hp.trans hq.symm) hz))
    · exact Or.inl hz

end Plane

open Plane

theorem cap_planar {α : Type} [DecidableEq α] (U : UniverseOf α)
    (row col side : Nat → Nat → α) (A B C : Nat) (_hc : 3 ≤ C)
    (w : List Corner) (hw : FaceOK A B C w)
    (z : Nat) (h : ∀ d ∈ w, d.v.z = z) (hz : z = 0 ∨ z+1 = C) :
    odd U (w.flatMap (stamps B C row col side)) + 4 ≤ w.length := by
  apply score U (A+B) Point.y Point.x hw _ _ _
    (fun y => [row z y]) (fun x => [col z x]) (by simp) (by simp)
  · intro d hd
    obtain ⟨hp,hq⟩ := all_coords Point.z hw.2.1 h hd
    simp [stamps,h d hd,hp,hq,hz]
  · intro d hd
    obtain ⟨hp,hq⟩ := all_coords Point.z hw.2.1 h hd
    exact on_cap (hw.1 d hd) hp (h d hd) hq
  · intro d hd
    have := (hw.1 d hd).2.1.2.1
    omega
  · intro d hd
    have := (hw.1 d hd).2.1.1
    omega

theorem side_planar {α : Type} [DecidableEq α] (U : UniverseOf α)
    (row col side : Nat → Nat → α) (A B C : Nat) (_hc : 3 ≤ C)
    (w : List Corner) (hw : FaceOK A B C w)
    (y : Nat) (h : ∀ d ∈ w, d.v.y = y) (hy : y = 0 ∨ y+1 = B)
    (away : ∀ d ∈ w, d.v.z ≠ 0 ∧ d.v.z+1 ≠ C) :
    odd U (w.flatMap (stamps B C row col side)) + 4 ≤ w.length := by
  apply score U (A+C) Point.z Point.x hw _ _ _
    (fun z => if 2 ≤ z ∧ z+3 ≤ C then [side y z] else []) (fun _ => [])
    (by intro k; split <;> simp) (by simp)
  · intro d hd
    obtain ⟨hp,hq⟩ := all_coords Point.y hw.2.1 h hd
    obtain ⟨hz,hz'⟩ := away d hd
    simp [stamps,hz,hz',onSide,h d hd,hp,hq,hy]
  · intro d hd
    obtain ⟨hp,hq⟩ := all_coords Point.y hw.2.1 h hd
    exact on_side (hw.1 d hd) hp (h d hd) hq
  · intro d hd
    have := (hw.1 d hd).2.1.2.2
    omega
  · intro d hd
    have := (hw.1 d hd).2.1.1
    omega

#print axioms cap_planar
#print axioms side_planar
end GridGenus

