import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_99019 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (3364391057407 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446736311271983104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  refine ⟨⟨[⟨.and, [0, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [3, 11]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.not, [15]⟩, ⟨.and, [10, 15]⟩], 0⟩, ?_, by decide, ?_, 16, 17, by decide, by decide, by decide +kernel, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · intro k g hg a ha
    have hb : ∀ k' (hk : k' < 12), ∀ a ∈ ([⟨.and, [0, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [6, 9]⟩, ⟨.and, [3, 11]⟩, ⟨.and, [1, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.not, [15]⟩, ⟨.and, [10, 15]⟩] : List PEqualNP.CircuitLowerBounds.Gate)[k'].inputs, a < 6 + k' := by decide
    obtain ⟨hk, hgk⟩ := List.getElem?_eq_some_iff.mp hg
    exact hb k hk a (hgk ▸ ha)
