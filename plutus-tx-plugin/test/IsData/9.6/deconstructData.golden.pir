let
  data (Tuple2 :: * -> * -> *) a b | Tuple2_match where
    Tuple2 : a -> b -> Tuple2 a b
  !caseList' : all a r. r -> (a -> list a -> r) -> list a -> r
    = /\a r -> \(z : r) (f : a -> list a -> r) (xs : list a) -> case r xs [f, z]
  !equalsInteger : integer -> integer -> bool = equalsInteger
  data (Maybe :: * -> *) a | Maybe_match where
    Just : a -> Maybe a
    Nothing : Maybe a
  !casePair : all a b r. pair a b -> (a -> b -> r) -> r
    = /\a b r -> \(p : pair a b) (f : a -> b -> r) -> case r p [f]
  !chooseData : all a. data -> a -> a -> a -> a -> a -> a -> a
    = /\a ->
        \(d : data)
         (constr : a)
         (map : a)
         (list : a)
         (integer : a)
         (bytes : a)
         (value : a) ->
          chooseData {a} d constr map list integer bytes
  !unsafeDataAsB : data -> bytestring = unBData
  !unsafeDataAsConstr : data -> pair integer (list data) = unConstrData
  !unsafeDataAsI : data -> integer = unIData
  !unsafeDataAsList : data -> list data = unListData
  !unsafeDataAsMap : data -> list (pair data data) = unMapData
  ~matchDataMaybe :
     all r.
       data ->
       (integer -> list data -> Maybe r) ->
       (list (pair data data) -> Maybe r) ->
       (list data -> Maybe r) ->
       (integer -> Maybe r) ->
       (bytestring -> Maybe r) ->
       Maybe r
    = /\r ->
        \(d : data) ->
          let
            !d : data = d
          in
          \(constrCase : integer -> list data -> Maybe r)
           (mapCase : list (pair data data) -> Maybe r)
           (listCase : list data -> Maybe r)
           (iCase : integer -> Maybe r)
           (bCase : bytestring -> Maybe r) ->
            chooseData
              {unit -> Maybe r}
              d
              (\(ds : unit) ->
                 casePair
                   {integer}
                   {list data}
                   {Maybe r}
                   (unsafeDataAsConstr d)
                   (\(l : integer) ->
                      let
                        !l : integer = l
                      in
                      \(r : list data) ->
                        let
                          !r : list data = r
                        in
                        constrCase l r))
              (\(ds : unit) -> mapCase (unsafeDataAsMap d))
              (\(ds : unit) -> listCase (unsafeDataAsList d))
              (\(ds : unit) -> iCase (unsafeDataAsI d))
              (\(ds : unit) -> bCase (unsafeDataAsB d))
              (\(ds : unit) -> Nothing {r})
              ()
  ~`$fFromDataTuple2_$cfromBuiltinData` :
     all a b.
       (\a -> data -> Maybe a) a ->
       (\a -> data -> Maybe a) b ->
       data ->
       Maybe (Tuple2 a b)
    = /\a b ->
        \(`$dFromData` : (\a -> data -> Maybe a) a)
         (`$dFromData` : (\a -> data -> Maybe a) b)
         (d : data) ->
          let
            !d : data = d
          in
          matchDataMaybe
            {Tuple2 a b}
            d
            (\(index : integer) ->
               let
                 !index : integer = index
               in
               \(args : list data) ->
                 let
                   !args : list data = args
                 in
                 case
                   (all dead. Maybe (Tuple2 a b))
                   (equalsInteger 0 index)
                   [ (/\dead -> Nothing {Tuple2 a b})
                   , (/\dead ->
                        Maybe_match
                          {Tuple2 data (list data)}
                          (caseList'
                             {data}
                             {Maybe (Tuple2 data (list data))}
                             (Nothing {Tuple2 data (list data)})
                             (\(h : data) ->
                                let
                                  !h : data = h
                                in
                                \(t : list data) ->
                                  let
                                    !t : list data = t
                                  in
                                  Just
                                    {Tuple2 data (list data)}
                                    (Tuple2 {data} {list data} h t))
                             args)
                          {all dead. Maybe (Tuple2 a b)}
                          (\(ds : Tuple2 data (list data)) ->
                             /\dead ->
                               Tuple2_match
                                 {data}
                                 {list data}
                                 ds
                                 {Maybe (Tuple2 a b)}
                                 (\(ds : data) (ds : list data) ->
                                    Maybe_match
                                      {a}
                                      (`$dFromData` ds)
                                      {all dead. Maybe (Tuple2 a b)}
                                      (\(arg : a) ->
                                         /\dead ->
                                           Maybe_match
                                             {data}
                                             (caseList'
                                                {data}
                                                {Maybe data}
                                                (Nothing {data})
                                                (\(h : data) ->
                                                   let
                                                     !h : data = h
                                                   in
                                                   \(ds : list data) ->
                                                     Just {data} h)
                                                ds)
                                             {all dead. Maybe (Tuple2 a b)}
                                             (\(ds : data) ->
                                                /\dead ->
                                                  Maybe_match
                                                    {b}
                                                    (`$dFromData` ds)
                                                    {all dead.
                                                       Maybe (Tuple2 a b)}
                                                    (\(arg : b) ->
                                                       /\dead ->
                                                         Just
                                                           {Tuple2 a b}
                                                           (Tuple2
                                                              {a}
                                                              {b}
                                                              arg
                                                              arg))
                                                    (/\dead ->
                                                       Nothing {Tuple2 a b})
                                                    {all dead. dead})
                                             (/\dead -> Nothing {Tuple2 a b})
                                             {all dead. dead})
                                      (/\dead -> Nothing {Tuple2 a b})
                                      {all dead. dead}))
                          (/\dead -> Nothing {Tuple2 a b})
                          {all dead. dead}) ]
                   {all dead. dead})
            (\(ds : list (pair data data)) -> Nothing {Tuple2 a b})
            (\(ds : list data) -> Nothing {Tuple2 a b})
            (\(ds : integer) -> Nothing {Tuple2 a b})
            (\(ds : bytestring) -> Nothing {Tuple2 a b})
  ~`$fFromDataTuple2` :
     all a b.
       (\a -> data -> Maybe a) a ->
       (\a -> data -> Maybe a) b ->
       (\a -> data -> Maybe a) (Tuple2 a b)
    = `$fFromDataTuple2_$cfromBuiltinData`
  ~`$fFromDataInteger_$cfromBuiltinData` : data -> Maybe integer
    = \(d : data) ->
        let
          !d : data = d
        in
        matchDataMaybe
          {integer}
          d
          (\(ds : integer) (ds : list data) -> Nothing {integer})
          (\(ds : list (pair data data)) -> Nothing {integer})
          (\(ds : list data) -> Nothing {integer})
          (\(ds : integer) -> Just {integer} ds)
          (\(ds : bytestring) -> Nothing {integer})
  ~`$fFromDataInteger` : (\a -> data -> Maybe a) integer
    = `$fFromDataInteger_$cfromBuiltinData`
  ~`$dFromData` : (\a -> data -> Maybe a) (Tuple2 integer integer)
    = `$fFromDataTuple2`
        {integer}
        {integer}
        `$fFromDataInteger`
        `$fFromDataInteger`
  ~fromBuiltinData : all a. (\a -> data -> Maybe a) a -> data -> Maybe a
    = /\a -> \(v : (\a -> data -> Maybe a) a) -> v
in
\(ds : data) ->
  let
    !ds : data = ds
  in
  fromBuiltinData {Tuple2 integer integer} `$dFromData` ds