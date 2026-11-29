import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80628 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 48182650728 (6 * i.val + j.val)) C := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [5, 14]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [1, 17]⟩, ⟨.or, [13, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [3, 17]⟩, ⟨.or, [20, 4]⟩, ⟨.or, [2, 12]⟩, ⟨.or, [11, 22]⟩, ⟨.and, [15, 8]⟩, ⟨.and, [23, 7]⟩, ⟨.or, [18, 26]⟩, ⟨.or, [19, 5]⟩, ⟨.or, [25, 27]⟩, ⟨.and, [14, 22]⟩, ⟨.or, [21, 30]⟩, ⟨.and, [24, 28]⟩, ⟨.or, [31, 29]⟩, ⟨.or, [32, 33]⟩, ⟨.or, [16, 34]⟩], 35⟩, ?_, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide +kernel
  · decide
  · decide +kernel
