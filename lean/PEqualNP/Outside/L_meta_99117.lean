import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_99117 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 14 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (93823562634591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446650250146916512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [4, 9]⟩, ⟨.not, [6]⟩, ⟨.or, [11, 13]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [8, 17]⟩, ⟨.not, [18]⟩], 0⟩, ?_, by decide, ?_, 19, 17, by decide, by decide, by decide +kernel, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · intro k g hg a ha
    have hb : ∀ k' (hk : k' < 14), ∀ a ∈ ([⟨.or, [2, 3]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [4, 9]⟩, ⟨.not, [6]⟩, ⟨.or, [11, 13]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [8, 17]⟩, ⟨.not, [18]⟩] : List PEqualNP.CircuitLowerBounds.Gate)[k'].inputs, a < 6 + k' := by decide
    obtain ⟨hk, hgk⟩ := List.getElem?_eq_some_iff.mp hg
    exact hb k hk a (hgk ▸ ha)
