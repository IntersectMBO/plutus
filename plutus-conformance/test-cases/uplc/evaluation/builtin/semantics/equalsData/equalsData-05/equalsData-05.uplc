-- Lists of different lengths are not equal, even if one is a prefix of the other
(program 1.0.0
 [
  [(builtin equalsData)
   (con data (List [I 0, I 1]))
  ]
 (con data (List [I 0]))
 ]
)
