import Recovery.Pinning

/-! Moving between an induced subgraph and the ambient vertex type. -/
namespace Recovery
open CliqueCompletion Separator
noncomputable section
open Classical

variable {V : Type} {G : Graph V} {D : V → Prop} {b : V → V}

def vertices (G : Graph V) (D : V → Prop) : List (Subtype D) :=
  (G.vs.filter (fun i => decide (D i))).attachWith D
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2)

theorem entries (G : Graph V) (D : V → Prop) :
    (vertices G D).unattach = G.vs.filter (fun i => decide (D i)) :=
  List.unattach_attachWith

def induce (G : Graph V) (D : V → Prop) : Graph (Subtype D) where
  vs := vertices G D
  unique := by
    have h : (vertices G D).unattach.Nodup := by rw [entries]; exact G.unique.filter _
    unfold List.unattach at h
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map] at h
    exact List.Pairwise.imp (fun {x y} ne eq => ne (congrArg Subtype.val eq)) h
  full := by
    intro x
    unfold vertices
    rw [List.mem_attachWith]
    simp [G.full,x.property]
  edge x y := G.edge x.val y.val
  sym := fun h => G.sym h

def up (P : Subtype D → Prop) (i : V) := ∃ h : D i, P ⟨i,h⟩

theorem upSub (P : Subtype D → Prop) {i : V} : up P i → D i :=
  fun ⟨h,_⟩ => h

theorem upEq (P : Subtype D → Prop) (x : Subtype D) : up P x.val ↔ P x :=
  ⟨fun ⟨_,h⟩ => h,fun h => ⟨x.property,h⟩⟩

theorem sizeInduced (G : Graph V) (D : V → Prop) :
    (induce G D).vs.length = size G D := by
  change (vertices G D).length = _
  unfold vertices size mass
  rw [List.length_attachWith]
  induction G.vs with
  | nil => simp
  | cons i l ih =>
    by_cases h : D i <;> simp [h,ih,Nat.add_comm]

theorem onSubset (G : Graph V) (D : V → Prop) (f : Subtype D → Nat) (g : V → Nat)
    (agree : ∀ i, ∀ h : D i, f ⟨i,h⟩ = g i) (zero : ∀ i, ¬D i → g i = 0) :
    total (induce G D).vs f = total G.vs g := by
  change total (vertices G D) f = _
  unfold total
  rw [List.map_subtype agree,entries]
  induction G.vs with
  | nil => simp
  | cons i l ih =>
    by_cases h : D i
    · simp [h,ih]
    · simp [h,ih,zero i h]

theorem upSize (G : Graph V) (P : Subtype D → Prop) :
    size (induce G D) P = size G (up P) := by
  apply onSubset
  · intro i h
    exact congrArg one (propext (upEq P ⟨i,h⟩).symm)
  · intro i h
    exact no (fun u => h (upSub P u))

def down (b : V → V) (sd : Stable D b) (x : Subtype D) : Subtype D :=
  ⟨b x.val,(sd x.val).mpr x.property⟩

theorem downLegal (hb : Legal G b) (sd : Stable D b) :
    Legal (induce G D) (down b sd) := by
  constructor
  · intro x; exact Subtype.ext (hb.1 x.val)
  · intro x
    rcases hb.2 x.val with h|h
    · exact .inl (Subtype.ext h)
    · exact .inr h

theorem downPM (hb : PM G b) (sd : Stable D b) :
    PM (induce G D) (down b sd) :=
  ⟨downLegal hb.1 sd,fun i h => hb.2 i.val (congrArg Subtype.val h)⟩

def lift (b : V → V) (p : Subtype D → Subtype D) (i : V) :=
  if h : D i then (p ⟨i,h⟩).val else b i

theorem onDomain (b : V → V) (p : Subtype D → Subtype D) {i : V} (di : D i) :
    lift b p i = (p ⟨i,di⟩).val := by simp [lift,di]
theorem offDomain (b : V → V) (p : Subtype D → Subtype D) {i : V} (di : ¬D i) :
    lift b p i = b i := by simp [lift,di]

theorem liftPM (hb : PM G b) (sd : Stable D b) {p : Subtype D → Subtype D}
    (hp : PM (induce G D) p) : PM G (lift b p) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    by_cases h : D i
    · rw [onDomain _ _ h,onDomain _ _ (p ⟨i,h⟩).property,hp.1.1]
    · rw [offDomain _ _ h,offDomain _ _ (mt (sd i).mp h),hb.1.1]
  · intro i
    by_cases h : D i
    · rw [onDomain _ _ h]
      exact .inr ((hp.1.2 _).resolve_left (hp.2 ⟨i,h⟩))
    · rw [offDomain _ _ h]
      exact hb.1.2 i
  · intro i
    by_cases h : D i
    · rw [onDomain _ _ h]
      exact fun e => hp.2 ⟨i,h⟩ (Subtype.ext e)
    · rw [offDomain _ _ h]
      exact hb.2 i

def restrictColor (c : Color V) (D : V → Prop) : Color (Subtype D) where
  w i j := c.w i.val j.val
  sym i j := c.sym i.val j.val
  unit i j := c.unit i.val j.val
  zero i := c.zero i.val

theorem localScore (G : Graph V) (c : Color V) (b : V → V) (sd : Stable D b)
    (p : Subtype D → Subtype D) :
    score G c (lift b p) + score (induce G D) (restrictColor c D) (down b sd) =
    score G c b + score (induce G D) (restrictColor c D) p := by
  have split (f : Subtype D → Subtype D) :
      score G c (lift b f) = score (induce G D) (restrictColor c D) f +
        total G.vs (fun i => one (¬D i)*atVertex c b i) := by
    have h : score (induce G D) (restrictColor c D) f =
        total G.vs (fun i => one (D i)*atVertex c (lift b f) i) := by
      apply onSubset
      · intro i h
        simp [atVertex,restrictColor,onDomain b f h,h]
      · intro i h; simp [h]
    rw [h,←addTotal]
    apply changeTotal
    intro i _
    by_cases hi : D i
    · simp [hi]
    · simp [hi,atVertex,offDomain b f hi]
  have eq : lift b (down b sd) = b := by
    funext i
    by_cases h : D i
    · rw [onDomain _ _ h]; rfl
    · exact offDomain _ _ h
  have h := split (down b sd)
  rw [eq] at h
  rw [split p,h]
  omega

theorem shortIsLocal (G : Graph V) (sd : Stable D b)
    (p : Subtype D → Subtype D) :
    size G (diff b (lift b p)) = size (induce G D) (diff (down b sd) p) := by
  symm
  apply onSubset
  · intro i h
    have eq : diff (down b sd) p ⟨i,h⟩ ↔ diff b (lift b p) i := by
      unfold diff
      rw [onDomain _ _ h]
      exact not_congr (iff_of_eq (by simp [Subtype.ext_iff,down]))
    rw [eq]
  · intro i h
    exact no (fun g => g (offDomain _ _ h))

end
end Recovery
