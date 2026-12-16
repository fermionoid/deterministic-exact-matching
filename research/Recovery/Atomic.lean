import Recovery.Decision

/-! A part is independent if every completion on the current domain
respects it. An atom has no nontrivial independent subpart. -/
namespace Recovery
open CliqueCompletion Separator
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {b f : V → V}
  {D U H X Z : V → Prop} {C : V → V → Prop} {a : Nat}

def Inside (U D : V → Prop) := ∀ i, U i → D i

def FreePart (G : Graph V) (b : V → V) (D H : V → Prop) :=
  ∀ f, PM G f → Outside b f D → Stable H f

def Atom (G : Graph V) (b : V → V) (U : V → Prop) :=
  ∀ H, FreePart G b U H → ∀ x, U x → H x → Inside U H

def Easy (G : Graph V) (U : V → Prop) (a : Nat) :=
  size G U ≤ a ∨ ∃ X Z C, Slots G U a X Z C ∧ Inside U (region X Z C)

theorem restrictOutside (sub : Inside U D) (h : Outside b f U) : Outside b f D :=
  fun i v => h i (mt (sub i) v)

theorem FreePart.shrink (free : FreePart G b D H) (sub : Inside U D) :
    FreePart G b U H := fun f hf fo => free f hf (restrictOutside sub fo)

theorem Atom.side (atom : Atom G b U) (sub : Inside U D)
    (free : FreePart G b D H) : Inside U H ∨ Inside U (rest D H) := by
  by_cases hit : ∃ i, U i ∧ H i
  · obtain ⟨i,ui,hi⟩ := hit
    exact .inl (atom H (free.shrink sub) i ui hi)
  exact .inr fun i ui => ⟨sub i ui,fun hi => hit ⟨i,ui,hi⟩⟩

theorem Slots.free (sl : Slots G D a X Z C) (sd : Stable D b) :
    FreePart G b D (region X Z C) :=
  fun _ hf out => sl.stays hf (preserves hf sd out)

theorem Slots.serves (sl : Slots G D a X Z C) (hb : PM G b) (sd : Stable D b)
    {z : V} (hz : Z z) : size G (users b C z) = 1 := by
  have ge := oneUser hb (sl.odd z hz)
  have sub (i : V) (h : unionOf Z (users b C) i) : X i := by
    obtain ⟨u,hu,hc⟩ := h
    exact userBound hb sd (fun _ t => (sl.sub u _ hu t).1)
      (fun i j => sl.boundary u i j hu) hc
  have eq : selected G Z (fun i => one (i=z)) = 1 := by
    have e := totalOne G.unique z (fun i => one (Z i))
    simpa [selected, Nat.mul_comm, G.full, hz] using e
  by_cases e : size G (users b C z) = 1
  · exact e
  have h : selected G Z (fun i => 1+one (i=z)) ≤
      selected G Z (fun i => size G (users b C i)) := by
    apply selectedLe
    intro i hi
    by_cases zi : i=z
    · subst i; simp; omega
    · rw [no zi, Nat.add_zero]; exact oneUser hb (sl.odd i hi)
  rw [selectedAdd,eq,selectedConst,Nat.mul_one,sumSizes G (usersApart b sl.disjoint)] at h
  have hi := subSize (G:=G) sub
  have := sl.equal
  omega

theorem Slots.uniqueUser (sl : Slots G D a X Z C) (hb : PM G b) (sd : Stable D b)
    {z i j : V} (hz : Z z) (hi : users b C z i) (hj : users b C z j) : i=j := by
  by_cases eq : i=j
  · exact eq
  have k : size G (fun w => w=i ∨ w=j) ≤ size G (users b C z) := by
    apply subSize
    rintro w (rfl|rfl) <;> assumption
  rw [countTwo eq, sl.serves hb sd hz] at k
  omega

theorem Slots.user (sl : Slots G D a X Z C) (hb : PM G b)
    {z : V} (hz : Z z) : ∃ i, users b C z i := by
  apply Classical.byContradiction
  intro h
  have eq : users b C z = fun _=>False :=
    funext fun i => propext (iff_of_false (fun v => h ⟨i,v⟩) id)
  have := oneUser hb (sl.odd z hz)
  simp [eq,size,mass] at this


def intersects (U Z : V → Prop) (C : V → V → Prop) (z : V) :=
  Z z ∧ ∃ i, U i ∧ C z i

theorem Slots.meetingUser (sl : Slots G D a X Z C)
    (sd : Stable D b) (su : Stable U b) (sub : Inside U D) (atom : Atom G b U)
    (big : a < size G U) {z i : V} (hit : intersects U Z C z)
    (used : users b C z i) : U i := by
  by_cases ui : U i
  · exact ui
  obtain ⟨hz,x,ux,cx⟩ := hit
  let H := fun j => U j ∧ C z j
  have free : FreePart G b U H := by
    intro f hf out
    have fu := preserves hf su out
    have fd := preserves hf sd (restrictOutside sub out)
    have vi : users f C z i := by unfold users; rwa [out i ui]
    have closed (j : V) (h : H j) : H (f j) := by
      have u := (fu j).mpr h.1
      refine ⟨u,?_⟩
      apply Classical.byContradiction
      intro nc
      have dj : users f C z (f j) := ⟨by rw [hf.1.1 j]; exact h.2,nc⟩
      exact ui ((sl.uniqueUser hf fd hz dj vi) ▸ u)
    intro j
    exact ⟨fun h=>by simpa only [hf.1.1 j] using closed (f j) h,closed j⟩
  have incl := atom H free x ux ⟨ux,cx⟩
  have small : size G U ≤ size G (C z) := subSize (fun j u=>(incl j u).2)
  exact False.elim (Nat.not_le_of_lt big (Nat.le_trans small (sl.small z hz)))

theorem Slots.cutOdd (sl : Slots G D a X Z C) (hb : PM G b)
    (sd : Stable D b) (su : Stable U b) {z i : V} (hz : Z z)
    (used : users b C z i) (ui : U i) :
    OddNat (size G (fun j => U j ∧ C z j)) := by
  let T := fun j => U j ∧ C z j ∧ j ≠ b i
  have whole (j : V) (tj : T j) : T (b j) := by
    refine ⟨(su j).mpr tj.1,?_,?_⟩
    · apply Classical.byContradiction
      intro nc
      have second : users b C z (b j) := ⟨by rw [hb.1.1 j]; exact tj.2.1,nc⟩
      have e := sl.uniqueUser hb sd hz second used
      exact tj.2.2 (by rw [←e,hb.1.1])
    · intro eq
      have e := congrArg b eq
      rw [hb.1.1,hb.1.1] at e
      exact used.2 (e ▸ tj.2.1)
  obtain ⟨k,e⟩ := pairedEven G b hb.1.1 T (fun j h=>⟨hb.2 j,whole j h⟩)
  have cnt := addSize (G:=G) (A:=T) (B:=fun j => j=b i) (C:=fun j => U j ∧ C z j)
    (by have := (su i).mpr ui; have := used.1; unfold T; grind)
    (fun _ h=>h.2.2)
  rw [singleton,e] at cnt
  exact ⟨k,cnt⟩

/-- Slot descriptions survive any further deletions of whole pairs, after
passing to a single component of allowed edges. -/
theorem Slots.hereditary (sl : Slots G D a X Z C) (hb : PM G b) (sd : Stable D b)
    (su : Stable U b) (sub : Inside U (region X Z C)) (atom : Atom G b U) :
    Easy G U a := by
  by_cases small : size G U ≤ a
  · exact .inl small
  let W := intersects U Z C
  let Y := fun i => U i ∧ X i
  let A := fun z i => U i ∧ C z i
  have du : Inside U D := fun i h => sl.subset (sub i h)
  have take {z i : V} (hz : W z) (use : users b C z i) : U i :=
    sl.meetingUser sd su du atom (Nat.lt_of_not_ge small) hz use
  have dis : apart W C := fun z w i h k => sl.disjoint z w i h.1 k.1
  have eq : Y = unionOf W (users b C) := by
    funext i; apply propext
    constructor
    · rintro ⟨ui,xi⟩
      obtain ⟨z,hz,c⟩ := sl.toUser hb sd xi
      exact ⟨z,⟨hz,b i,(su i).mpr ui,c.1⟩,c⟩
    · rintro ⟨z,hz,c⟩
      exact ⟨take hz c,userBound hb sd (fun _ h=>(sl.sub z _ hz.1 h).1)
        (fun v j => sl.boundary z v j hz.1) c⟩
  refine .inr ⟨Y,W,A,⟨fun i h=>h.1,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro z i hz hi
    exact ⟨hi.1,fun v => (sl.sub _ _ hz.1 hi.2).2 v.2⟩
  · intro z w i h k ci cj
    exact dis z w i h k ci.2 cj.2
  · intro z hz
    obtain ⟨i,c⟩ := sl.user hb hz.1
    exact sl.cutOdd hb sd su hz.1 c (take hz c)
  · intro z i j hz ci uj e
    exact (sl.boundary z i j hz.1 ci.2 (du j uj) e).imp (fun h=>⟨uj,h⟩) (fun h=>⟨uj,h⟩)
  · rw [eq,←sumSizes G (usersApart b dis)]
    have val := selectedEq (Z:=W) (f:=fun z=>size G (users b C z)) (g:=fun _=>1)
        G (fun _ h=>sl.serves hb sd h.1)
    rw [val,selectedConst,Nat.mul_one]
  · intro z hz
    exact Nat.le_trans (subSize (fun _ h=>h.2)) (sl.small z hz.1)
  · intro i u
    rcases sub i u with h|⟨z,hz,ci⟩
    · exact .inl ⟨u,h⟩
    · exact .inr ⟨z,⟨hz,i,u,ci⟩,u,ci⟩


end
end Recovery
