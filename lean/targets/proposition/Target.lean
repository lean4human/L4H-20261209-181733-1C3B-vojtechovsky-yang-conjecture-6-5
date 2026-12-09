import Mathlib

open scoped _root_.Quandles

universe u

-- The inverse operations are uniquely determined by the bijective rows.
private abbrev VY65RackTable (A : Type*) :=
  { op : A → A → A // (∀ x, Function.Bijective (op x)) ∧
      (∀ x y z, op x (op y z) = op (op x y) (op x z)) }

private def vy65Iso {A B : Type*} (f : A ≃ B) (op : A → A → A) (op' : B → B → B) : Prop :=
  ∀ x y, f (op x y) = op' (f x) (f y)

private theorem vy65IsoSymm {A B : Type*} {f : A ≃ B} {op : A → A → A} {op' : B → B → B}
    (h : vy65Iso f op op') : vy65Iso f.symm op' op := by
  intro x y
  apply f.injective
  rw [f.apply_symm_apply, h, f.apply_symm_apply, f.apply_symm_apply]

private theorem vy65IsoTrans {A B C : Type*} {f : A ≃ B} {g : B ≃ C}
    {op : A → A → A} {op' : B → B → B} {op'' : C → C → C}
    (h : vy65Iso f op op') (h' : vy65Iso g op' op'') : vy65Iso (f.trans g) op op'' := by
  intro x y
  change g (f (op x y)) = op'' (g (f x)) (g (f y))
  rw [h, h']

private def vy65TableSetoid (A : Type*) : Setoid (VY65RackTable A) where
  r T U := ∃ f : A ≃ A, vy65Iso f T.val U.val
  iseqv := ⟨fun _ => ⟨Equiv.refl _, fun _ _ => rfl⟩,
    fun ⟨f, h⟩ => ⟨f.symm, vy65IsoSymm h⟩,
    fun ⟨f, h⟩ ⟨g, k⟩ => ⟨f.trans g, vy65IsoTrans h k⟩⟩

/-- Rack operation tables on `Fin n` modulo isomorphisms of the actual operations. -/
def VY65RackClass (n : ℕ) := Quotient (vy65TableSetoid (Fin n))

private def vy65MedialLaw {A : Type*} (op : A → A → A) : Prop :=
  ∀ x u v y, op (op x u) (op v y) = op (op x v) (op u y)

private def vy65TwoReductiveLaw {A : Type*} (op : A → A → A) : Prop :=
  ∀ x y u v, op (op x u) v = op (op y u) v

private def vy65IdempotentLaw {A : Type*} (op : A → A → A) : Prop :=
  ∀ x, op x x = x

private theorem vy65MedialOfIso {A B : Type*} {f : A ≃ B}
    {op : A → A → A} {op' : B → B → B} (h : vy65Iso f op op') (hm : vy65MedialLaw op) :
    vy65MedialLaw op' := by
  intro x u v y
  obtain ⟨x, rfl⟩ := f.surjective x
  obtain ⟨u, rfl⟩ := f.surjective u
  obtain ⟨v, rfl⟩ := f.surjective v
  obtain ⟨y, rfl⟩ := f.surjective y
  have hf : ∀ x y, f (op x y) = op' (f x) (f y) := h
  simpa only [hf] using congrArg f (hm x u v y)

private theorem vy65TwoReductiveOfIso {A B : Type*} {f : A ≃ B}
    {op : A → A → A} {op' : B → B → B} (h : vy65Iso f op op') (hr : vy65TwoReductiveLaw op) :
    vy65TwoReductiveLaw op' := by
  intro x y u v
  obtain ⟨x, rfl⟩ := f.surjective x
  obtain ⟨y, rfl⟩ := f.surjective y
  obtain ⟨u, rfl⟩ := f.surjective u
  obtain ⟨v, rfl⟩ := f.surjective v
  have hf : ∀ x y, f (op x y) = op' (f x) (f y) := h
  simpa only [hf] using congrArg f (hr x y u v)

private theorem vy65IdempotentOfIso {A B : Type*} {f : A ≃ B}
    {op : A → A → A} {op' : B → B → B} (h : vy65Iso f op op') (hi : vy65IdempotentLaw op) :
    vy65IdempotentLaw op' := by
  intro x
  obtain ⟨x, rfl⟩ := f.surjective x
  have hf : ∀ x y, f (op x y) = op' (f x) (f y) := h
  simpa only [hf] using congrArg f (hi x)

private def vy65MedialClass {n : ℕ} (c : VY65RackClass n) : Prop :=
  Quotient.lift (s := vy65TableSetoid (Fin n)) (fun T : VY65RackTable (Fin n) => vy65MedialLaw T.val)
    (fun _ _ he => by
      obtain ⟨_, h⟩ := he
      exact propext ⟨vy65MedialOfIso h, vy65MedialOfIso (vy65IsoSymm h)⟩) c

private def vy65TwoReductiveClass {n : ℕ} (c : VY65RackClass n) : Prop :=
  Quotient.lift (s := vy65TableSetoid (Fin n)) (fun T : VY65RackTable (Fin n) => vy65TwoReductiveLaw T.val)
    (fun _ _ he => by
      obtain ⟨_, h⟩ := he
      exact propext ⟨vy65TwoReductiveOfIso h, vy65TwoReductiveOfIso (vy65IsoSymm h)⟩) c

private def vy65QuandleClass {n : ℕ} (c : VY65RackClass n) : Prop :=
  Quotient.lift (s := vy65TableSetoid (Fin n)) (fun T : VY65RackTable (Fin n) => vy65IdempotentLaw T.val)
    (fun _ _ he => by
      obtain ⟨_, h⟩ := he
      exact propext ⟨vy65IdempotentOfIso h, vy65IdempotentOfIso (vy65IsoSymm h)⟩) c

/-- Number of isomorphism classes of medial racks of order `n`. -/
noncomputable def vy65MedialRackCount (n : ℕ) : ℕ := Nat.card { c : VY65RackClass n // vy65MedialClass c }

/-- Number of isomorphism classes of 2-reductive racks of order `n`. -/
noncomputable def vy65TwoReductiveRackCount (n : ℕ) : ℕ :=
  Nat.card { c : VY65RackClass n // vy65TwoReductiveClass c }

/-- Number of isomorphism classes of medial quandles of order `n`. -/
noncomputable def vy65MedialQuandleCount (n : ℕ) : ℕ :=
  Nat.card { c : VY65RackClass n // vy65MedialClass c ∧ vy65QuandleClass c }

/-- Number of isomorphism classes of 2-reductive quandles of order `n`. -/
noncomputable def vy65TwoReductiveQuandleCount (n : ℕ) : ℕ :=
  Nat.card { c : VY65RackClass n // vy65TwoReductiveClass c ∧ vy65QuandleClass c }

/-- The four-variable 2-reductive identity for a left rack. -/
def vy65RackTwoReductive (R : Type*) [Rack R] : Prop :=
  ∀ x y u v : R, (x ◃ u) ◃ v = (y ◃ u) ◃ v

/-- Vojtěchovský–Yang Conjecture 6.5, including its stated idempotence consequence. -/
def wishpool_target_prop : Prop :=
  ∀ p : ℕ, p.Prime →
    vy65MedialRackCount p - vy65TwoReductiveRackCount p = p - 2 ∧
    vy65MedialQuandleCount p - vy65TwoReductiveQuandleCount p = p - 2 ∧
    ∀ (R : Type u) [Rack R], Nat.card R = p → Rack.IsAbelian R →
      ¬ vy65RackTwoReductive R → ∀ x : R, x ◃ x = x
