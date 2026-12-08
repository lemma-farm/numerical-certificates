import Translation.ReducedJetAtoms

namespace AlpogeBuckmaster.Translation.ReducedJet
open private t x weight primary secondary polar shift scaled from Certificate.ReducedJet
open private Formula.atoms_add Formula.atoms_mul Formula.atoms_pow Formula.atoms_neg
  Formula.atoms_integer Formula.atoms_ofNat from Translation.ReducedJetAtoms
noncomputable section

def AtomBudget (allowed : Source → Prop) (n : ℕ) (f : Formula) : Prop :=
  ∀ s i j, (s,i,j) ∈ f.atoms → allowed s ∧ (s = .slope → i ≤ n)

namespace AtomBudget

theorem monotone {f : Formula} {p q : Source → Prop} {n m : ℕ} (h : AtomBudget p n f)
    (pq : ∀ s, p s → q s) (nm : n ≤ m) : AtomBudget q m f :=
  fun s i j e => ⟨pq s (h s i j e).1, fun h' => ((h s i j e).2 h').trans nm⟩

theorem derive {f : Formula} {p : Source → Prop} {n : ℕ} (h : AtomBudget p n f) (a : Axis) :
    AtomBudget p (n+1) (f.partial a) :=
  f.atomBudget_partial a n p h

theorem mixed {f : Formula} {p : Source → Prop} {n : ℕ} (h : AtomBudget p n f) (a b : ℕ) :
    AtomBudget p (n+a+b) (f.mixed a b) := by
  have iter (ax : Axis) (F : Formula) (m k : ℕ) (hF : AtomBudget p m F) :
      AtomBudget p (m+k) ((Formula.partial ax)^[k] F) := by
    induction k with
    | zero => exact hF
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.derive ax
  exact iter .height _ _ _ (iter .radial f n a h)

theorem neg {f : Formula} (h : AtomBudget p n f) : AtomBudget p n (-f) := h

theorem add {f g : Formula} (hf : AtomBudget p n f) (hg : AtomBudget p n g) :
    AtomBudget p n (f+g) := by
  intro s i j h
  exact (List.mem_append.mp h).elim (hf s i j) (hg s i j)

theorem sub {f g : Formula} (hf : AtomBudget p n f) (hg : AtomBudget p n g) :
    AtomBudget p n (f-g) := hf.add hg.neg

theorem mul {f g : Formula} (hf : AtomBudget p n f) (hg : AtomBudget p n g) :
    AtomBudget p n (f*g) := by
  intro s i j h
  exact (List.mem_append.mp h).elim (hf s i j) (hg s i j)

theorem pow {f : Formula} (hf : AtomBudget p n f) (k : ℕ) : AtomBudget p n (f^k) := hf

theorem integer (p : Source → Prop) (n : ℕ) (z : ℤ) : AtomBudget p n (Formula.integer z) :=
  fun _ _ _ h => by cases h

theorem imaginary (p : Source → Prop) (n : ℕ) (z : ℤ) : AtomBudget p n (Formula.imaginary z) :=
  fun _ _ _ h => by cases h

theorem atom {s : Source} (hp : p s) : AtomBudget p 0 (Formula.source s 0 0) := by
  intro u a b h
  simp only [Formula.atoms,List.mem_singleton,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩
  exact ⟨hp, fun _ => le_rfl⟩

end AtomBudget

private theorem scaled_atoms {f : Formula} {p : Source → Prop}
    (x₀ : p .radialCoordinate) (s₀ : p .slope)
    (hf : AtomBudget (fun s => p s ∧ s ≠ .slope) 0 f) :
    AtomBudget p 0 (scaled f) := by
  have rad : AtomBudget p 0 t := AtomBudget.atom x₀
  have r : AtomBudget p 0 (f.partial .radial) := by
    intro s i j h
    have e := hf.derive .radial s i j h
    exact ⟨e.1.1, fun h => (e.1.2 h).elim⟩
  have one : AtomBudget p 0 1 := AtomBudget.integer p 0 1
  have two : AtomBudget p 0 2 := AtomBudget.integer p 0 2
  have I := (AtomBudget.imaginary p 0 1).mul (AtomBudget.atom s₀)
  exact ((rad.mul (one.sub rad)).mul r).add ((two.add I).mul (hf.monotone (fun _ h => h.1) le_rfl))

private theorem weight_atoms {p : Source → Prop} (h : p .radialCoordinate) (l u : ℕ) :
    AtomBudget p 0 (weight l u) := by
  have ht : AtomBudget p 0 t := AtomBudget.atom h
  have one : AtomBudget p 0 1 := AtomBudget.integer p 0 1
  exact (ht.pow l).mul ((one.sub ht).pow u)

private theorem polar_atoms {p : Source → Prop} (h : p .heightCoordinate) :
    AtomBudget p 0 polar := by
  have hx : AtomBudget p 0 x := AtomBudget.atom h
  have one : AtomBudget p 0 1 := AtomBudget.integer p 0 1
  exact one.sub (hx.mul hx)

theorem nonaxis_budget (m : ℤ) (l h : ℕ) (i : Fin 3) :
    AtomBudget (fun s => s ≠ .origin ∧ s ≠ .axisCoefficient) 0 (nonaxis m l h i) := by
  let ok : Source → Prop := fun s => s ≠ .origin ∧ s ≠ .axisCoefficient
  let good : Source → Prop := fun s => ok s ∧ s ≠ .slope
  have t' : good .radialCoordinate := by simp [good,ok]
  have x' : good .heightCoordinate := by simp [good,ok]
  have r' : good .primary := by simp [good,ok]
  have p' : good .secondary := by simp [good,ok]
  have ur := ((weight_atoms t' l h).mul ((polar_atoms x').pow 2)).mul (AtomBudget.atom r')
  have up := ((weight_atoms t' l h).mul ((polar_atoms x').pow 2)).mul (AtomBudget.atom p')
  have support (f : Formula) (n : ℕ) (h : AtomBudget good n f) : AtomBudget ok 0 f :=
    fun s i j e => ⟨(h s i j e).1.1, fun h' => ((h s i j e).1.2 h').elim⟩
  have a := scaled_atoms (p:=ok) t'.1 (by simp [ok]) ur
  have b := ((polar_atoms x').mul up).derive .height
  fin_cases i
  · exact support _ _ ur
  · exact support _ _ up
  · exact (AtomBudget.imaginary ok 0 m).mul (a.sub (support _ _ b))

theorem axis_budget (h : ℕ) (i : Fin 3) : AtomBudget (fun _ => True) 0 (axis h i) := by
  let ok : Source → Prop := fun _ => True
  let good : Source → Prop := fun s => ok s ∧ s ≠ .slope
  have t' : good .radialCoordinate := by simp [good,ok]
  have x' : good .heightCoordinate := by simp [good,ok]
  have g' : good .origin := by simp [good,ok]
  have a' : good .axisCoefficient := by simp [good,ok]
  have r' : good .primary := by simp [good,ok]
  have W := weight_atoms t' 1 h
  have F := (((AtomBudget.atom a').mul (AtomBudget.atom g')).mul (AtomBudget.atom x')).add (AtomBudget.atom r')
  have support (f : Formula) (n : ℕ) (h : AtomBudget good n f) : AtomBudget ok 0 f :=
    fun s i j e => ⟨trivial, fun h' => ((h s i j e).1.2 h').elim⟩
  fin_cases i
  · exact ((support _ _ W).mul (support _ _ (((polar_atoms x').mul F).derive .height))).neg
  · exact (scaled_atoms trivial trivial (W.mul F)).neg
  · exact (support _ _ W).mul (AtomBudget.atom trivial)

end
end AlpogeBuckmaster.Translation.ReducedJet
