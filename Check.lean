import Erdos41Even

/-! Checks that `Erdos41Even.erdos41_even` proves `Erdos41Even.statement` and prints the axioms the
proof depends on. -/

theorem check : Erdos41Even.statement := Erdos41Even.erdos41_even

#print axioms check
