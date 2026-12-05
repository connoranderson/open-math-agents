import NewtonPacked9UB0
import NewtonPacked9UB1
import NewtonPacked9UB2
namespace PolygonShell.NewtonPacked9
set_option maxRecDepth 50000
theorem up_all (j:Fin 27):upOK j:=by
  fin_cases j
  · exact upTest0 0
  · exact upTest0 1
  · exact upTest0 2
  · exact upTest0 3
  · exact upTest0 4
  · exact upTest0 5
  · exact upTest0 6
  · exact upTest0 7
  · exact upTest0 8
  · exact upTest1 0
  · exact upTest1 1
  · exact upTest1 2
  · exact upTest1 3
  · exact upTest1 4
  · exact upTest1 5
  · exact upTest1 6
  · exact upTest1 7
  · exact upTest1 8
  · exact upTest2 0
  · exact upTest2 1
  · exact upTest2 2
  · exact upTest2 3
  · exact upTest2 4
  · exact upTest2 5
  · exact upTest2 6
  · exact upTest2 7
  · exact upTest2 8
end PolygonShell.NewtonPacked9
