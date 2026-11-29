import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_76447 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 20 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 6885395734 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [8, 3]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [1, 14]⟩, ⟨.or, [1, 13]⟩, ⟨.or, [15, 4]⟩, ⟨.or, [10, 15]⟩, ⟨.or, [12, 4]⟩, ⟨.and, [16, 11]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [16, 22]⟩, ⟨.and, [18, 23]⟩, ⟨.and, [17, 10]⟩, ⟨.or, [19, 24]⟩, ⟨.or, [21, 25]⟩, ⟨.and, [27, 20]⟩, ⟨.or, [28, 26]⟩, ⟨.or, [30, 29]⟩], 31⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide +kernel
  · decide
  · decide +kernel
