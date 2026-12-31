import Activate
/-!
Additional vertices and edges in a finite oriented map.
An untouched vertex orbit supplies a merge whenever it is first linked
to the portion already containing the distinguished darts.
-/
namespace GridGenus.Surface
open List Thin
set_option autoImplicit false
set_option maxHeartbeats 2000000

abbrev endpts := Thin.slots
abbrev attach := Thin.turn

def conn (L K : List Dart) (f : Dart → Dart) (es : List Dart) : Prop :=
  ∀ P : Dart → Prop, (∀ x ∈ K, P x) → (∀ x ∈ L, P (f x) ↔ P x) →
    (∀ e ∈ es, P e ↔ P e.swap) → ∀ x ∈ L, P x

variable {L K Z es : List Dart} {f g : Dart → Dart}

theorem attach_valid (hg : Valid L g) (hs : endpts es ⊆ L) : Valid L (attach g es) :=
  turn_valid hg hs


theorem attach_perm {ts : List Dart} (g : Dart → Dart)
    (hn : (endpts es).Nodup) (hp : es.Perm ts) : attach g es = attach g ts := by
  have h : (slots es).Perm (slots ts) := hp.flatMap_right (fun d : Dart => [d,d.swap])
  funext d
  by_cases hd : d ∈ slots es
  · exact (turn_on (f:=g) hn hd).trans
      (turn_on (f:=g) (h.nodup_iff.mp hn) (h.subset hd)).symm
  · exact (turn_off (f:=g) hd).trans
      (turn_off (f:=g) (fun he => hd (h.symm.subset he))).symm

private theorem attach_le (hg : Valid L g) (hs : endpts es ⊆ L) :
    cycles L (attach g es) ≤ cycles L g + es.length := by
  induction es generalizing g with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    have he : e ∈ L := hs (mem_cons_self ..)
    have hr : e.swap ∈ L := hs (mem_cons_of_mem _ (mem_cons_self ..))
    have h := ih (valid_swap hg he hr)
      (fun _ hx => hs (mem_cons_of_mem _ (mem_cons_of_mem _ hx)))
    have c := cycles_swap_le hg he hr
    change cycles L (attach (swapF g e e.swap) es) ≤ _
    rw [length_cons]
    omega

private def hit (f : Dart → Dart) (Z : List Dart) (x : Dart) : Prop :=
  ∃ z ∈ Z, orbit f z x

private def cross (f : Dart → Dart) (Z : List Dart) (d : Dart) : Prop :=
  (hit f Z d ∧ ¬hit f Z d.swap) ∨ (hit f Z d.swap ∧ ¬hit f Z d)

private def supply (f : Dart → Dart) (Z es : List Dart) : Prop :=
  ∀ T, T ⊆ Z → T ≠ [] → ∃ d ∈ es, cross f T d

/-- Every nonempty family of untouched vertex orbits has an outgoing edge. -/
private theorem supply_of_conn (hv : Valid L f) (hz : Z ⊆ L)
    (ho : ∀ x ∈ Z, ∀ y ∈ K, ¬orbit f x y) (hc : conn L K f es) : supply f Z es := by
  intro T ht ne
  apply Classical.byContradiction
  intro bad
  have onK : ∀ x ∈ K, ¬hit f T x := by
    rintro x hx ⟨z,hz,oz⟩
    exact ho z (ht hz) x hx oz
  have inv : ∀ x ∈ L, (¬hit f T (f x)) ↔ ¬hit f T x := by
    intro x hx
    apply not_congr
    constructor
    · rintro ⟨z,hz,oz⟩
      exact ⟨z,hz,orbit_trans oz (orbit_symm hv hx (orbit_step f x))⟩
    · rintro ⟨z,hz,oz⟩
      exact ⟨z,hz,orbit_trans oz (orbit_step f x)⟩
  have along : ∀ e ∈ es, (¬hit f T e) ↔ ¬hit f T e.swap := by
    intro e he
    exact ⟨fun h h' => bad ⟨e,he,.inr ⟨h',h⟩⟩, fun h h' => bad ⟨e,he,.inl ⟨h',h⟩⟩⟩
  obtain ⟨x,hx⟩ := exists_mem_of_ne_nil T ne
  exact hc (fun x => ¬hit f T x) onK inv along x (hz (ht hx)) ⟨x,hx,orbit_refl ..⟩

private def frozen (L Z : List Dart) (f g : Dart → Dart) : Prop :=
  ∀ z ∈ Z, ∀ x ∈ L, orbit f z x → g x = f x

private theorem frozen_hit {x y : Dart} (hv : Valid L f) (hz : Z ⊆ L)
    (hf : frozen L Z f g) (hx : hit f Z x) (h : orbit g x y) : hit f Z y := by
  obtain ⟨z,hz',oz⟩ := hx
  obtain ⟨n,rfl⟩ := h
  refine ⟨z,hz',?_⟩
  induction n with
  | zero => exact oz
  | succ n ih =>
    rw [Upper.iterate,hf z hz' _ (orbit_mem hv (hz hz') ih) ih]
    exact orbit_trans ih (orbit_step ..)

private theorem forced_merge {d : Dart} (hv : Valid L f) (hg : Valid L g)
    (hz : Z ⊆ L) (hf : frozen L Z f g) (hd : d ∈ L) (hx : cross f Z d) :
    ¬orbit g d d.swap := by
  intro h
  rcases hx with ⟨a,b⟩|⟨a,b⟩
  · exact b (frozen_hit hv hz hf a h)
  · exact b (frozen_hit hv hz hf a (orbit_symm hg hd h))

private theorem extract {x : Dart} {xs : List Dart} (hx : x ∈ xs) :
    ∃ ys, xs.Perm (x::ys) := by
  obtain ⟨s,t,rfl⟩ := mem_iff_append.mp hx
  exact ⟨s++t,perm_middle⟩

/-- A crossing meets exactly one of the represented orbits. -/
private theorem extract_orbit {d : Dart} (hv : Valid L f) (hz : Z ⊆ L)
    (hn : Z.Nodup) (hi : ∀ x ∈ Z, ∀ y ∈ Z, orbit f x y → x=y)
    (hx : cross f Z d) :
    ∃ z T, Z.Perm (z::T) ∧ ¬hit f T d ∧ ¬hit f T d.swap := by
  have aux : ∀ x y, hit f Z x → ¬hit f Z y →
      ∃ z T, Z.Perm (z::T) ∧ ¬hit f T x ∧ ¬hit f T y := by
    rintro x y ⟨z,hz',oz⟩ out
    obtain ⟨T,hT⟩ := extract hz'
    have sub : T ⊆ Z := fun _ ht => hT.symm.subset (mem_cons_of_mem _ ht)
    refine ⟨z,T,hT,?_,?_⟩
    · rintro ⟨w,hw,ow⟩
      have eq := hi w (sub hw) z hz' (orbit_trans ow (orbit_symm hv (hz hz') oz))
      exact (nodup_cons.mp (hT.nodup_iff.mp hn)).1 (eq ▸ hw)
    · rintro ⟨w,hw,ow⟩
      exact out ⟨w,sub hw,ow⟩
  rcases hx with ⟨h,k⟩ | ⟨h,k⟩
  · exact aux _ _ h k
  · obtain ⟨z,T,hT,a,b⟩ := aux _ _ h k
    exact ⟨z,T,hT,b,a⟩

private theorem supply_rest {T rs : List Dart} {d : Dart}
    (hs : supply f Z es) (ht : T ⊆ Z) (hp : es.Perm (d::rs))
    (ha : ¬hit f T d) (hb : ¬hit f T d.swap) : supply f T rs := by
  intro W hw ne
  obtain ⟨e,he,h⟩ := hs W (fun _ hx => ht (hw hx)) ne
  refine ⟨e,?_,h⟩
  rcases mem_cons.mp (hp.subset he) with rfl|mem
  · rcases h with ⟨⟨z,hz,oz⟩,_⟩|⟨⟨z,hz,oz⟩,_⟩
    · exact False.elim (ha ⟨z,hw hz,oz⟩)
    · exact False.elim (hb ⟨z,hw hz,oz⟩)
  · exact mem

private theorem frozen_rest {T : List Dart} {d : Dart}
    (hf : frozen L Z f g) (ht : T ⊆ Z) (ha : ¬hit f T d) (hb : ¬hit f T d.swap) :
    frozen L T f (swapF g d d.swap) := by
  intro z hz x hx h
  have ne : x ≠ d := fun e => ha ⟨z,hz,e ▸ h⟩
  have ne' : x ≠ d.swap := fun e => hb ⟨z,hz,e ▸ h⟩
  rw [swapF, if_neg ne, if_neg ne', hf z (ht hz) x hx h]

private theorem attach_aux {L Z es : List Dart} {f g : Dart → Dart}
    (hv : Valid L f) (hg : Valid L g)
    (hd : (endpts es).Nodup) (he : endpts es ⊆ L)
    (hz : Z ⊆ L) (hn : Z.Nodup) (hi : ∀ x ∈ Z, ∀ y ∈ Z, orbit f x y → x=y)
    (hf : frozen L Z f g) (hs : supply f Z es) :
    cycles L (attach g es) + 2*Z.length ≤ cycles L g + es.length := by
  by_cases ne : Z = []
  · subst Z; simpa using attach_le hg he
  obtain ⟨d,mem,hx⟩ := hs Z (fun _ h => h) ne
  obtain ⟨z,T,hT,ha,hb⟩ := extract_orbit hv hz hn hi hx
  obtain ⟨rs,hp⟩ := extract mem
  have sub : T ⊆ Z := fun _ ht => hT.symm.subset (mem_cons_of_mem _ ht)
  have slotperm : (endpts es).Perm (d :: d.swap :: endpts rs) :=
    hp.flatMap_right (fun x : Dart => [x,x.swap])
  have sub' : d :: d.swap :: endpts rs ⊆ L := fun _ ht => he (slotperm.symm.subset ht)
  have md := sub' (mem_cons_self ..)
  have mr := sub' (mem_cons_of_mem _ (mem_cons_self ..))
  have merge := cycles_merge hg md mr (forced_merge hv hg hz hf md hx)
  have nd' := (nodup_cons.mp (nodup_cons.mp (slotperm.nodup_iff.mp hd)).2).2
  have rest : endpts rs ⊆ L := fun _ hm => sub' (mem_cons_of_mem _ (mem_cons_of_mem _ hm))
  have step := attach_aux hv (valid_swap hg md mr) nd' rest
    (fun _ ht => hz (sub ht)) (nodup_cons.mp (hT.nodup_iff.mp hn)).2
    (fun x xt y yt => hi x (sub xt) y (sub yt))
    (frozen_rest hf sub ha hb) (supply_rest hs sub hp ha hb)
  rw [attach_perm g hd hp, hT.length_eq, hp.length_eq, length_cons, length_cons]
  change cycles L (attach (swapF g d d.swap) rs) + _ ≤ _
  omega
termination_by Z.length
decreasing_by
  rw [hT.length_eq, length_cons]
  omega

/-- Adding all complementary edges costs at least one merge for each
    represented vertex disjoint from the distinguished darts. -/
theorem attach_bound (hv : Valid L f) (hg : Valid L g) (_hs : K ⊆ L)
    (off : ∀ d, d ∉ K → g d = f d)
    (hslots : (endpts es).Nodup ∧ endpts es ⊆ L ∧ ∀ x ∈ endpts es, x ∉ K)
    (hz : Z ⊆ L) (hn : Z.Nodup) (hi : ∀ x ∈ Z, ∀ y ∈ Z, orbit f x y → x=y)
    (ho : ∀ x ∈ Z, ∀ y ∈ K, ¬orbit f x y) (hc : conn L K f es) :
    cycles L (attach g es) + 2*Z.length ≤ cycles L g + es.length := by
  exact attach_aux hv hg hslots.1 hslots.2.1 hz hn hi
    (fun z hz x _ ox => off x (fun hx => ho z hz x hx ox)) (supply_of_conn hv hz ho hc)

end GridGenus.Surface

