import Q1Grover.BorrowedTable

namespace Q1Grover.Borrowed.TableTest

-- One unchanged row, with a nontrivial column. Wire 2 is restored.
theorem relay : Table.Checks (n := 2) (k := 1)
    (fun i => if i = 0 then 1 else 3) (fun i => if i = 0 then 3 else 2)
    [(0,2)] [(2,1)] [(0,2)] [(2,1)] := by decide +kernel

/-- info: 'Q1Grover.Borrowed.TableTest.relay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms relay

/-- info: 'Q1Grover.Borrowed.Table.realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Table.realize

end Q1Grover.Borrowed.TableTest
