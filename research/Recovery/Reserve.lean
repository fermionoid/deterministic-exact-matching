import Recovery.Switches

/-! Independent changes are stored by the sums their sublists realize. -/
namespace Recovery
open CliqueCompletion Separator
noncomputable section
open Classical
variable {V : Type}

def Bank (G : Graph V) (c : Color V) (b : V → V)
    (P : (V → V) → Prop) (S : V → Prop) (A : List Nat) : Prop :=
  ∀ U : List Nat, U.Sublist A →
    ∃ f, PM G f ∧ Within b f S ∧ gain G c b f U.sum ∧ (f=b ∨ P f)

variable {G : Graph V} {o : Order V} {c : Color V} {b f g : V → V}
  {P Q : (V → V) → Prop} {S W : V → Prop} {A : List Nat}

theorem expandBank (bank : Bank G c b P S A) (sub : ∀ i, S i → W i)
    (upgrade : ∀ f, P f → Q f) : Bank G c b Q W A := by
  intro U hu
  obtain ⟨q,pm,used,eq,mode⟩ := bank U hu
  exact ⟨q,pm,fun i h => sub i (used i h),eq,mode.imp_right (upgrade q)⟩

theorem emptyBank (hb : PM G b) : Bank G c b P S [] := by
  intro U h
  have nil : U = [] := by
    have := List.Sublist.length_le h
    exact List.length_eq_zero_iff.mp (by simp_all)
  exact ⟨b,hb,fun _ h => (h rfl).elim,by simp [nil,gain],.inl rfl⟩

theorem newBank (hb : PM G b) (bank : Bank G c b P S A)
    {x : Nat} (hf : PM G f) (fixed : Agrees b f S) (inc : gain G c b f x)
    (fp : P f) (cat : ∀ g, P g → P (combine b f g)) :
    Bank G c b P (fun i => S i ∨ diff b f i) (x::A) := by
  intro U h
  rcases List.sublist_cons_iff.mp h with h|⟨B,eq,sub⟩
  · exact expandBank bank (fun i hi => .inl hi) (fun _ hp => hp) U h
  obtain ⟨g,hg,used,eg,mode⟩ := bank B sub
  have dis (i : V) (a : diff b f i) : g i = b i := by
    apply Classical.byContradiction
    intro h
    exact a (fixed i (used i h))
  have sum := compScores G c dis
  have part : Within b (combine b f g) (fun i => S i ∨ diff b f i) := by
    intro i h
    by_cases d : diff b f i
    · exact .inr d
    · have e : f i=b i := Classical.byContradiction d
      exact .inl (used i (by unfold diff at *; rwa [compRight _ _ _ e] at h))
  refine ⟨combine b f g,compOk hb hf hg dis,part,?_,.inr ?_⟩
  · unfold gain at *
    rw [eq,List.sum_cons]
    omega
  · rcases mode with h|h
    · have eq : combine b f g = f := by
        funext i
        by_cases z : diff b f i
        · exact compLeft _ _ _ z
        · have y : f i=b i := Classical.byContradiction z
          rw [compRight _ _ _ y,y,h]
      rwa [eq]
    · exact cat g h

theorem stableExtend (st : Stable S b) (hb : PM G b) (hf : PM G f) :
    Stable (fun i => S i ∨ diff b f i) b := by
  intro i
  exact or_congr (st i) ((stableDiff hb.1.1 hf.1.1).1 i)

theorem extendBound {p : Nat} (short : Short G b f p) (S : V → Prop) :
    size G (fun i => S i ∨ diff b f i) ≤ size G S + 2*p := by
  exact Nat.le_trans (unionBound (A:=S) (B:=diff b f) (fun _ h => h))
    (Nat.add_le_add_left short _)

theorem growEarly {j k : Nat} (le : j ≤ k) (h : Early o b f j) : Early o b f k := by
  obtain ⟨x,hx,e⟩ := h
  exact ⟨x,by omega,e⟩

theorem zeroSumImpossible {j p q : Nat} {s : Color V} {B : List Nat}
    (hb : PM G b) (first : First G o c b) (sig : Signed c s) (pp : 1 ≤ p)
    (incoming : Bank G s b (fun u => Early o b u j) S A)
    (outgoing : Bank G (opposite s) b (fun u => Late o b u j) W B)
    (disjoint : ∀ i, S i → ¬W i)
    (ha : Bounded p A) (hB : Bounded q B)
    (na : A.length ≥ q) (nb : B.length ≥ p) : False := by
  obtain ⟨U,Y,ua,yb,same,pos⟩ := balance pp ha hB na nb
  obtain ⟨f,hf,fa,eqf,tagf⟩ := incoming U ua
  obtain ⟨g,hg,gb,eqg,tagg⟩ := outgoing Y yb
  have dis (i : V) (d : diff b f i) : g i=b i :=
    Classical.byContradiction fun n => disjoint i (fa i d) (gb i n)
  have comb := compOk hb hf hg dis
  have both := compScores G s dis
  have rev1 := oppositeScore G s hg.2
  have rev2 := oppositeScore G s hb.2
  unfold gain at eqf eqg
  have samec : score G s (combine b f g) = score G s b := by omega
  have e : Early o b f j := tagf.resolve_left (by intro e; rw [e] at eqf; omega)
  have later : Late o b g j := tagg.resolve_left (by intro e; rw [e] at eqg; omega)
  obtain ⟨x,_,h⟩ := compEarly e (.inl later)
  exact first _ comb (signedEq sig comb.2 hb.2 samec) x h

end
end Recovery
