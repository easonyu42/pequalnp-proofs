import PEqualNP.Defs

/-! A fooling set of 14 ones of the table: for every two of them the smallest subcube containing both holds a zero of the
table (Z j k). A cover by subcubes inside the table therefore needs a separate cube for each of them. -/

namespace PEqualNP.Outside.L_lib_7230

def code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0

def T : Nat := (4032637318 : Nat) + (1786128663 : Nat) * 4294967296

def P : Fin 14 → Fin 6 → Bool :=
  ![![true, false, false, false, false, false],
    ![false, true, false, false, false, false],
    ![true, true, true, false, false, false],
    ![false, false, false, true, false, false],
    ![true, true, false, true, false, false],
    ![true, false, true, true, false, false],
    ![false, false, false, false, true, false],
    ![true, true, false, false, true, false],
    ![false, false, true, true, true, false],
    ![false, false, false, false, false, true],
    ![true, false, false, false, true, true],
    ![false, false, true, false, true, true],
    ![true, true, false, true, true, true],
    ![false, true, true, true, true, true]]

def Z : Fin 14 → Fin 14 → Fin 6 → Bool :=
  ![![![true, false, false, false, false, false], ![false, false, false, false, false, false], ![true, true, false, false, false, false], ![false, false, false, false, false, false], ![true, true, false, false, false, false], ![true, false, true, false, false, false], ![false, false, false, false, false, false], ![true, true, false, false, false, false], ![false, false, false, false, false, false], ![false, false, false, false, false, false], ![true, false, false, false, true, false], ![false, false, false, false, false, false], ![true, true, false, false, false, false], ![false, false, false, false, false, false]],
    ![![false, false, false, false, false, false], ![false, true, false, false, false, false], ![true, true, false, false, false, false], ![false, false, false, false, false, false], ![true, true, false, false, false, false], ![false, false, false, false, false, false], ![false, false, false, false, false, false], ![true, true, false, false, false, false], ![false, false, false, false, false, false], ![false, false, false, false, false, false], ![false, false, false, false, false, false], ![false, false, false, false, false, false], ![true, true, false, false, false, false], ![false, true, true, false, false, false]],
    ![![true, true, false, false, false, false], ![true, true, false, false, false, false], ![true, true, true, false, false, false], ![false, false, false, false, false, false], ![true, true, false, false, false, false], ![true, false, true, false, false, false], ![false, false, false, false, false, false], ![true, true, false, false, false, false], ![false, false, true, false, false, false], ![false, false, false, false, false, false], ![true, true, false, false, false, false], ![false, false, true, false, false, false], ![true, true, false, false, false, false], ![false, true, true, false, false, false]],
    ![![false, false, false, false, false, false], ![false, false, false, false, false, false], ![false, false, false, false, false, false], ![false, false, false, true, false, false], ![true, false, false, true, false, false], ![true, false, false, true, false, false], ![false, false, false, false, false, false], ![false, false, false, false, false, false], ![false, false, true, true, false, false], ![false, false, false, false, false, false], ![false, false, false, false, false, false], ![false, false, false, false, false, false], ![true, false, false, true, false, false], ![false, true, false, true, false, false]],
    ![![true, true, false, false, false, false], ![true, true, false, false, false, false], ![true, true, false, false, false, false], ![true, false, false, true, false, false], ![true, true, false, true, false, false], ![true, false, false, true, false, false], ![false, false, false, false, false, false], ![true, true, false, false, false, false], ![true, false, false, true, false, false], ![false, false, false, false, false, false], ![true, true, false, false, false, false], ![false, false, false, false, false, false], ![true, true, false, true, true, false], ![false, true, false, true, false, false]],
    ![![true, false, true, false, false, false], ![false, false, false, false, false, false], ![true, false, true, false, false, false], ![true, false, false, true, false, false], ![true, false, false, true, false, false], ![true, false, true, true, false, false], ![false, false, false, false, false, false], ![true, true, false, false, false, false], ![false, false, true, true, false, false], ![false, false, false, false, false, false], ![true, false, true, false, false, false], ![false, false, true, false, false, false], ![true, false, false, true, false, false], ![false, false, true, true, false, false]],
    ![![false, false, false, false, false, false], ![false, false, false, false, false, false], ![false, false, false, false, false, false], ![false, false, false, false, false, false], ![false, false, false, false, false, false], ![false, false, false, false, false, false], ![false, false, false, false, true, false], ![true, false, false, false, true, false], ![false, false, false, true, true, false], ![false, false, false, false, false, false], ![true, false, false, false, true, false], ![false, false, false, false, true, true], ![true, false, false, false, true, false], ![false, false, false, true, true, false]],
    ![![true, true, false, false, false, false], ![true, true, false, false, false, false], ![true, true, false, false, false, false], ![false, false, false, false, false, false], ![true, true, false, false, false, false], ![true, true, false, false, false, false], ![true, false, false, false, true, false], ![true, true, false, false, true, false], ![true, false, false, false, true, false], ![false, false, false, false, false, false], ![true, false, false, false, true, false], ![true, false, false, false, true, false], ![true, true, false, true, true, false], ![true, true, true, false, true, false]],
    ![![false, false, false, false, false, false], ![false, false, false, false, false, false], ![false, false, true, false, false, false], ![false, false, true, true, false, false], ![true, false, false, true, false, false], ![false, false, true, true, false, false], ![false, false, false, true, true, false], ![true, false, false, false, true, false], ![false, false, true, true, true, false], ![false, false, false, false, false, false], ![true, false, false, false, true, false], ![false, false, true, true, true, true], ![false, false, false, true, true, false], ![false, false, true, true, true, true]],
    ![![false, false, false, false, false, false], ![false, false, false, false, false, false], ![false, false, false, false, false, false], ![false, false, false, false, false, false], ![false, false, false, false, false, false], ![false, false, false, false, false, false], ![false, false, false, false, false, false], ![false, false, false, false, false, false], ![false, false, false, false, false, false], ![false, false, false, false, false, true], ![false, false, false, false, true, true], ![false, false, false, false, true, true], ![true, true, false, false, false, true], ![false, true, true, false, false, true]],
    ![![true, false, false, false, true, false], ![false, false, false, false, false, false], ![true, true, false, false, false, false], ![false, false, false, false, false, false], ![true, true, false, false, false, false], ![true, false, true, false, false, false], ![true, false, false, false, true, false], ![true, false, false, false, true, false], ![true, false, false, false, true, false], ![false, false, false, false, true, true], ![true, false, false, false, true, true], ![false, false, false, false, true, true], ![true, true, false, false, true, true], ![false, false, false, false, true, true]],
    ![![false, false, false, false, false, false], ![false, false, false, false, false, false], ![false, false, true, false, false, false], ![false, false, false, false, false, false], ![false, false, false, false, false, false], ![false, false, true, false, false, false], ![false, false, false, false, true, true], ![true, false, false, false, true, false], ![false, false, true, true, true, true], ![false, false, false, false, true, true], ![false, false, false, false, true, true], ![false, false, true, false, true, true], ![false, false, false, false, true, true], ![false, false, true, true, true, true]],
    ![![true, true, false, false, false, false], ![true, true, false, false, false, false], ![true, true, false, false, false, false], ![true, false, false, true, false, false], ![true, true, false, true, true, false], ![true, false, false, true, false, false], ![true, false, false, false, true, false], ![true, true, false, true, true, false], ![false, false, false, true, true, false], ![true, true, false, false, false, true], ![true, true, false, false, true, true], ![false, false, false, false, true, true], ![true, true, false, true, true, true], ![false, true, false, true, true, true]],
    ![![false, false, false, false, false, false], ![false, true, true, false, false, false], ![false, true, true, false, false, false], ![false, true, false, true, false, false], ![false, true, false, true, false, false], ![false, false, true, true, false, false], ![false, false, false, true, true, false], ![true, true, true, false, true, false], ![false, false, true, true, true, true], ![false, true, true, false, false, true], ![false, false, false, false, true, true], ![false, false, true, true, true, true], ![false, true, false, true, true, true], ![false, true, true, true, true, true]]]

theorem hP : ∀ j : Fin 14, Nat.testBit T (code (P j)) = true := by decide +kernel

theorem hZ : ∀ j k : Fin 14, j ≠ k →
    Nat.testBit T (code (Z j k)) = false ∧ ∀ i : Fin 6, P j i = P k i → Z j k i = P j i := by decide +kernel

theorem join1 : ∀ (ci : Fin 3) (ai bi zi : Bool), (ai = bi → zi = ai) →
    (ci = (2 : Fin 3) ∨ ci = (if ai then 1 else 0)) → (ci = (2 : Fin 3) ∨ ci = (if bi then 1 else 0)) →
    (ci = (2 : Fin 3) ∨ ci = (if zi then 1 else 0)) := by decide

end PEqualNP.Outside.L_lib_7230

theorem PEqualNP.Outside.L_lib_7230 :
  (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((4032637318 : Nat) + (1786128663 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro h
  obtain ⟨cover, hcard, hcov⟩ := h
  have hc : ∀ j : Fin 14, ∃ c ∈ cover, ∀ i : Fin 6, c i = (2 : Fin 3) ∨ c i = (if PEqualNP.Outside.L_lib_7230.P j i then 1 else 0) :=
    fun j => (hcov (PEqualNP.Outside.L_lib_7230.P j)).mp (PEqualNP.Outside.L_lib_7230.hP j)
  let f : Fin 14 → (Fin 6 → Fin 3) := fun j => Classical.choose (hc j)
  have hf : ∀ j, f j ∈ cover := fun j => (Classical.choose_spec (hc j)).1
  have hfc : ∀ j, ∀ i : Fin 6, f j i = (2 : Fin 3) ∨ f j i = (if PEqualNP.Outside.L_lib_7230.P j i then 1 else 0) :=
    fun j => (Classical.choose_spec (hc j)).2
  have inj : Function.Injective f := by
    intro j k hjk
    by_contra hne
    have hz := PEqualNP.Outside.L_lib_7230.hZ j k hne
    have hk : ∀ i : Fin 6, f j i = (2 : Fin 3) ∨ f j i = (if PEqualNP.Outside.L_lib_7230.P k i then 1 else 0) := by
      rw [hjk]; exact hfc k
    have hin := (hcov (PEqualNP.Outside.L_lib_7230.Z j k)).mpr
      ⟨f j, hf j, fun i => PEqualNP.Outside.L_lib_7230.join1 _ _ _ _ (hz.2 i) (hfc j i) (hk i)⟩
    exact absurd (hin.symm.trans hz.1) (by decide)
  have hsub : Finset.univ.image f ⊆ cover := by
    intro c hc'
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hc'
    exact hf j
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_fin] at h1
  omega
