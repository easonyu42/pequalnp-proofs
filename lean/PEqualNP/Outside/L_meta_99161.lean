import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_99161 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 15 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (34218864230207 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446709854778212544 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) := by
  refine ⟨⟨[⟨.and, [0, 2]⟩, ⟨.not, [3]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [11]⟩, ⟨.not, [15]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [16, 17]⟩, ⟨.and, [14, 18]⟩], 0⟩, ?_, by decide, ?_, 19, 20, by decide, by decide, by decide +kernel, by decide +kernel⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · intro k g hg a ha
    have hb : ∀ k' (hk : k' < 15), ∀ a ∈ ([⟨.and, [0, 2]⟩, ⟨.not, [3]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [8, 10]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [0, 7]⟩, ⟨.or, [12, 13]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [11]⟩, ⟨.not, [15]⟩, ⟨.or, [11, 15]⟩, ⟨.and, [16, 17]⟩, ⟨.and, [14, 18]⟩] : List PEqualNP.CircuitLowerBounds.Gate)[k'].inputs, a < 6 + k' := by decide
    obtain ⟨hk, hgk⟩ := List.getElem?_eq_some_iff.mp hg
    exact hb k hk a (hgk ▸ ha)
