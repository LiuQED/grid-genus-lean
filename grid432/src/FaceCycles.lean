import Swap
import LongFaces
/-!
After every edge has been activated, the permutation on outgoing darts is
conjugate by reversal to the facial successor. We prove exact equality of the
two counts, including the separation and covering properties of representatives.
-/
namespace GridGenus.Thin
open List Upper
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {A B C : Nat} {R : Rotation A B C} {fs : List (List Corner)}

def full (R : Rotation A B C) (d : Dart) : Dart := (stepD R d.swap).swap

theorem faces_valid (_hf : Faces R fs) : Valid (darts A B C) (full R) := by
  have hp : ((darts A B C).map (stepD R)).Perm (darts A B C) := by
    have h := leave_perm R
    rw [corners,map_map] at h
    exact h
  have rev := rev_perm A B C
  refine ⟨?_,nd_darts ..⟩
  change ((darts A B C).map (Prod.swap ∘ (stepD R ∘ Prod.swap))).Perm _
  rw [← map_map,← map_map]
  exact (((rev.map (stepD R)).trans hp).map Prod.swap).trans rev

namespace FaceBridge
variable {L : List Dart} {f : Dart → Dart} {x y s t : Dart} {w : List Corner}

def mark (d : Corner) : Dart := (entry d).swap

theorem acts (hf : Faces R fs) (d : Corner) (hd : d ∈ fs.flatten) :
    full R (mark d) = (leave d).swap := by
  have e := (mem_corners (hf.perm.subset hd)).2
  simp [full,mark,entry,leave,stepD,e]

theorem all_marks (hf : Faces R fs) : (fs.flatten.map mark).Perm (darts A B C) := by
  have h := hf.perm.map entry
  rw [entry_perm] at h
  change (fs.flatten.map (Prod.swap ∘ entry)).Perm _
  rw [← map_map]
  exact (h.map Prod.swap).trans (rev_perm ..)

/-- Invariance of the marks of a closed walk, including its final seam. -/
theorem next_inside (hc : closed w)
    (act : ∀ d ∈ w, f (mark d) = (leave d).swap) (hx : x ∈ w.map mark) :
    f x ∈ w.map mark := by
  obtain ⟨d,hd,rfl⟩ := mem_map.mp hx
  rw [act d hd]
  obtain ⟨l,r,rfl⟩ := mem_iff_append.mp hd
  obtain ⟨_,s,h⟩ := walk_turn hc
  rw [cons_append,walk] at h
  have hm : ∀ e ∈ d::(r++l), mark e ∈ (l ++ d::r).map mark := by
    intro e he
    apply mem_map_of_mem
    simp only [mem_append,mem_cons] at he ⊢
    rcases he with a|a|a <;> simp [a]
  cases eq : r++l with
  | nil =>
    rw [eq] at h hm
    have he : leave d = entry d := Eq.trans (show leave d=s from h.2) h.1
    rw [he]
    exact hm d (by simp)
  | cons a t =>
    rw [eq] at h hm
    have he : leave d = entry a := h.2.1
    rw [he]
    exact hm a (by simp)

theorem stays (hc : closed w)
    (act : ∀ d ∈ w, f (mark d) = (leave d).swap)
    (hx : x ∈ w.map mark) (ho : orbit f x y) : y ∈ w.map mark := by
  obtain ⟨n,rfl⟩ := ho
  induction n with
  | zero => exact hx
  | succ n ih => rw [iterate]; exact next_inside hc act ih

/-- Every mark of a walk is reachable from its initial dart. -/
theorem reaches (hw : walk s w t) (act : ∀ d ∈ w, f (mark d) = (leave d).swap)
    (hx : x ∈ w.map mark) : orbit f s.swap x := by
  induction w generalizing s with
  | nil => simp at hx
  | cons d w ih =>
    obtain ⟨rfl,h'⟩ := hw
    rw [forall_mem_cons] at act
    rw [map_cons,mem_cons] at hx
    rcases hx with rfl|hm
    · exact orbit_refl ..
    · have st := orbit_step f (mark d)
      rw [act.1] at st
      exact orbit_trans st (ih h' act.2 hm)

theorem seed (hc : closed w) (act : ∀ d ∈ w, f (mark d) = (leave d).swap) :
    ∃ a ∈ w.map mark, ∀ x ∈ w.map mark, orbit f a x := by
  obtain ⟨ne,s,h⟩ := hc
  refine ⟨s.swap,?_,fun x hx => reaches h act hx⟩
  cases w with
  | nil => contradiction
  | cons d w =>
    rw [show s=entry d from h.1]
    exact mem_map_of_mem (mem_cons_self ..)


/-- One seed for each nonempty facial word. The flattened marks have no
    duplicates, so invariance of the head word excludes all cross-orbits. -/
theorem seeds (hv : Valid L f)
    (sub : fs.flatten.map mark ⊆ L) (nd : (fs.flatten.map mark).Nodup)
    (closedAll : ∀ w ∈ fs, closed w)
    (act : ∀ d ∈ fs.flatten, f (mark d) = (leave d).swap) :
    ∃ S, S.length=fs.length ∧ S ⊆ fs.flatten.map mark ∧
      Separate L f S ∧ Covers (fs.flatten.map mark) f S := by
  induction fs with
  | nil => exact ⟨[],rfl,by simp,⟨by simp,by simp,by simp⟩,by simp [Covers]⟩
  | cons w fs ih =>
    simp only [flatten_cons,map_append] at sub nd ⊢
    rw [flatten_cons,forall_mem_append] at act
    rw [forall_mem_cons] at closedAll
    obtain ⟨nw,nt,dis⟩ := pairwise_append.mp nd
    have st : fs.flatten.map mark ⊆ L :=
      fun _ hx => sub (mem_append.mpr (Or.inr hx))
    obtain ⟨T,len,ts,sep,cov⟩ := ih st nt closedAll.2 act.2
    obtain ⟨a,ha,reach⟩ := seed closedAll.1 act.1
    have al : a ∈ L := sub (mem_append.mpr (Or.inl ha))
    have out : ∀ x ∈ T, ¬ orbit f a x := by
      intro x hx ho
      have inside := stays closedAll.1 act.1 ha ho
      exact dis x inside x (ts hx) rfl
    refine ⟨a::T,by simp [len],?_,⟨?_,?_,?_⟩,?_⟩
    · intro x hx
      rcases mem_cons.mp hx with rfl|h
      · exact mem_append.mpr (Or.inl ha)
      · exact mem_append.mpr (Or.inr (ts h))
    · intro x hx
      rcases mem_cons.mp hx with rfl|h
      · exact al
      · exact sep.sub h
    · exact nodup_cons.mpr ⟨fun hm => out a hm (orbit_refl ..),sep.nd⟩
    · intro x hx y hy ho
      rcases mem_cons.mp hx with rfl|hx' <;> rcases mem_cons.mp hy with rfl|hy'
      · rfl
      · exact (out y hy' ho).elim
      · exact (out x hx' (orbit_symm hv (sep.sub hx') ho)).elim
      · exact sep.sep x hx' y hy' ho
    · intro x hx
      rcases mem_append.mp hx with hw|ht
      · exact ⟨a,mem_cons_self ..,reach x hw⟩
      obtain ⟨y,hy,ho⟩ := cov x ht
      exact ⟨y,mem_cons_of_mem a hy,ho⟩
end FaceBridge

theorem faces_cycles (hf : Faces R fs) (hv : Valid (darts A B C) (full R)) :
    cycles (darts A B C) (full R) = fs.length := by
  have hp := FaceBridge.all_marks hf
  obtain ⟨S,len,_,hs,hc⟩ := FaceBridge.seeds hv hp.subset
    (hp.nodup_iff.mpr hv.2) hf.cycles (FaceBridge.acts hf)
  rw [cycles_eq hv hs.sub hs.nd hs.sep (fun x hx => hc x (hp.symm.subset hx)),len]

theorem faces_le (hf : Faces R fs) (hv : Valid (darts A B C) (full R)) :
    fs.length ≤ cycles (darts A B C) (full R) :=
  Nat.le_of_eq (faces_cycles hf hv).symm

#print axioms faces_valid
#print axioms faces_cycles
#print axioms faces_le
end GridGenus.Thin
