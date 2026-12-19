import Std
set_option warningAsError true

theorem even_exchange (b x y : Int) :
    (b+x+y)^2 = (b+y+x)^2 := by grind

theorem odd_exchange (b x y : Int) :
    (b+x-y)^2 - (b+y-x)^2 = 4*b*(x-y) := by grind

theorem null_reference (x y : Int) :
    (x-y)^2 = (y-x)^2 := by grind

