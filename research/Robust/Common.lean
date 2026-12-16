import Robust.Exposure

/-! Two short exposures of the same pair can be completed by the same
repair, avoiding the interiors of both. This transfers a subgroup relation. -/
namespace Robust
open CliqueCompletion Separator Recovery
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B U H E S F W P : V → Prop}
  {b f p q : V → V} {c s : Color V} {x y z : V} {R h a j k r : Nat}
variable {o : Mode G} {T : Int → Prop}

def NoChange (G : Graph V) (D : V → Prop) (b : V → V)
    (c : Color V) (T : Int → Prop) (r : Nat) :=
  ∀ f, PM G f → Outside b f D → Short G b f r → Congruent G c T f b

def refuge (D : V → Prop) (b p q : V → V) (x y i : V) :=
  D i ∧ (i=x ∨ i=y ∨ (p i=b i ∧ q i=b i))

theorem refugeBoth (hb : PM G b) (sd : Stable D b)
    (hp : Opened G D b p x y) (hq : Opened G D b q x y) :
    Two G (refuge D b p q x y) p x y ∧ Two G (refuge D b p q x y) q x y ∧
    ∀ i, refuge D b p q x y i → p i=q i := by
  let E := refuge D b p q x y
  have dx := hp.first
  have dy := hp.second
  have ex : E x := ⟨dx,.inl rfl⟩
  have ey : E y := ⟨dy,.inr (.inl rfl)⟩
  have px := hp.left
  have py := hp.right
  have qx := hq.left
  have qy := hq.right
  have same (i : V) (hi : E i) : p i=q i := by unfold E refuge at hi; grind
  have cl (i : V) (hi : E i) : E (p i) := by
    have := (hp.stays sd i).mpr hi.1
    have := hp.legal.1 i
    have := hq.legal.1 i
    have := hb.1.1 i
    unfold E refuge at *
    grind
  have sp : Stable E p := fun i=>⟨fun h=>by simpa only [hp.legal.1 i] using cl (p i) h,cl i⟩
  have sq := stableOn hq.legal.1 (A:=E) (fun _ h=>h) sp (fun _ v=>(same _ v).symm)
  exact ⟨⟨hp.legal,sp,ex,ey,hp.ends.1,fun i _=>hp.ends.2 i⟩,
    ⟨hq.legal,sq,ex,ey,hq.ends.1,fun i _=>hq.ends.2 i⟩,same⟩

theorem filled (hp : Opened G D b p x y) (sub : Inside E D)
    (he : Two G E p x y) (hf : OnSet G E f) :
    PM G (pick E p f) ∧ Outside b (pick E p f) D := by
  refine ⟨⟨(pick_ok hp.legal hf.1 he.stable hf.stable).1,?_⟩,?_⟩
  · intro i
    by_cases h : E i
    · rw [pick_yes h]; exact (hf.2 _ h).1
    rw [pick_no h]
    exact fun v=>h (((hp.ends.2 i).mp v).elim (fun e=>e.symm ▸ he.first)
        (fun e=>e.symm ▸ he.second))
  · intro i nd
    rw [pick_no (mt (sub i) nd)]
    exact hp.outside i nd

variable [DecidableEq V]

theorem lost (hp : Opened G D b p x y) (hq : Opened G D b q x y) :
    size G D ≤ size G (refuge D b p q x y)+cost G b p+cost G b q := by
  unfold size mass cost costOn
  change total G.vs _ ≤ total G.vs _ + total G.vs _+total G.vs _
  rw [←addTotal,←addTotal]
  apply lessTotal
  intro i _
  have pp := hp.ends.2 i
  have qq := hq.ends.2 i
  unfold refuge charge one; grind

theorem afterFill (hb : PM G b) (hp : Opened G D b p x y)
    (he : Two G E p x y) (hf : OnSet G E f) :
    size G (diff b (pick E p f)) ≤ cost G b p + localChanges G E p f := by
  change total G.vs _ ≤ total G.vs _ + total G.vs _
  rw [←addTotal]
  apply lessTotal
  intro i _
  have pfix := hp.ends.2 i
  have := he.first
  have := he.second
  have := hb.2 i
  unfold diff
  by_cases ei : E i
  · rw [pick_yes ei]
    have := (hf.2 i ei).1
    unfold charge one; grind
  · rw [pick_no ei]
    unfold charge one; grind

theorem sameHoles (hb : PM G b) (sd : Stable D b) (fast : Fast G D o R (4*R+4))
    (ok : o.ok x y) (good : Universal T) (unchanged : NoChange G D b c T (2*R+1))
    (hp : Opened G D b p x y) (hq : Opened G D b q x y)
    (cp : cost G b p ≤ 2*R+2) (cq : cost G b q ≤ 2*R+2) :
    Congruent G c T p q := by
  let E := refuge D b p q x y
  obtain ⟨ep,eq,same⟩ := refugeBoth hb sd hp hq
  have sub : Inside E D := fun _ h=>h.1
  have h : size G D ≤ size G E+(4*R+4) := by have z := lost hp hq; unfold E; omega
  obtain ⟨f,hf,changes⟩ := fast E sub h p x y ep ok
  have sameCost : localChanges G E q f = localChanges G E p f := by
    apply sameSize
    intro i; by_cases e : E i
    · exact and_congr_right (fun _=>by rw [same i e])
    · exact iff_of_false (fun z=>e z.1) (fun z=>e z.1)
  have small (g : V → V) (hg : Opened G D b g x y) (e : Two G E g x y)
      (bound : cost G b g ≤ 2*R+2) (ch : localChanges G E g f ≤ 2*R) :
      Congruent G c T (pick E g f) b := by
    obtain ⟨pm,fo⟩ := filled hg sub e hf
    exact unchanged _ pm fo (Nat.le_trans (afterFill hb hg e hf) (by omega))
  have h1 := small p hp ep cp changes
  have h2 := small q hq eq cq (by rw [sameCost];exact changes)
  have delta := good.2 _ _ h1 h2
  have ze := priceSwap G E p f c
  have zf := priceSwap G E q f c
  have sameV : value G E c p=value G E c q := valueEq G _ _ same
  have := twice c (filled hp sub ep hf).1.1
  have := twice c (filled hq sub eq hf).1.1
  have := twice c hp.legal
  have := twice c hq.legal
  unfold Congruent
  rw [show weight G c p-weight G c q =
    (weight G c (pick E p f)-weight G c b)-(weight G c (pick E q f)-weight G c b) by omega]
  exact delta

end
end Robust
