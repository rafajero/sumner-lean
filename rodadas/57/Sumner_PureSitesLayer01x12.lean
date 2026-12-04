import Sumner_LeafCertificates
import Sumner_PureSites02

namespace SumnerLocal.ThreeArmBounds.Pivot.PureSites
open MixedBrooms SinkExtension AdaptiveReserve
open MixedBrooms.Attachment.Turn.Labels.Adaptive.Leafy.Mixed

set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

def g1896 : Edges 15 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (7,8), (10,9), (10,11), (10,12), (10,13)]

def g1897 : Edges 15 := [(0,9), (0,14), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (10,9), (10,11), (10,12), (10,13)]

def g1898 : Edges 15 := [(0,1), (0,9), (0,14), (3,2), (4,2), (5,2), (6,1), (7,6), (7,8), (10,9), (10,11), (10,12), (10,13)]

def g1899 : Edges 11 := [(0,1), (0,5), (0,10), (2,1), (3,2), (3,4), (6,5), (6,7), (6,8), (6,9)]

def g1900 : Edges 10 := [(1,0), (2,1), (2,3), (5,4), (5,6), (5,7), (5,8)]

def g1901 : Edges 5 := [(1,0), (2,1), (2,3)]

def g1902 : Edges 15 := [(0,1), (0,9), (0,14), (2,1), (6,1), (7,6), (7,8), (10,9), (10,11), (10,12), (10,13)]

def g1903 : Edges 12 := [(0,1), (0,6), (0,11), (2,1), (3,1), (4,3), (4,5), (7,6), (7,8), (7,9), (7,10)]

def g1904 : Edges 11 := [(1,0), (2,0), (3,2), (3,4), (6,5), (6,7), (6,8), (6,9)]

def g1905 : Edges 6 := [(1,0), (2,0), (3,2), (3,4)]

def g1906 : Edges 15 := [(0,1), (0,9), (0,14), (2,1), (2,3), (4,3), (5,3), (6,1), (7,6), (7,8), (10,9), (10,11), (10,12), (10,13)]

def g1907 : Edges 10 := [(0,4), (0,9), (2,1), (2,3), (5,4), (5,6), (5,7), (5,8)]

def g1908 : Edges 7 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5)]

noncomputable def a63roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 10 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 10)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

def g1909 : Edges 11 := [(0,5), (0,10), (1,2), (3,2), (4,2), (6,5), (6,7), (6,8), (6,9)]

noncomputable def a64roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 11 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 11)⟩, .inr ⟨(true,false),(2 : Fin 11)⟩, .inr ⟨(true,false),(3 : Fin 11)⟩, .inr ⟨(true,false),(4 : Fin 11)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(5 : Fin 11)⟩, .inr ⟨(true,false),(6 : Fin 11)⟩, .inr ⟨(true,false),(7 : Fin 11)⟩, .inr ⟨(true,false),(8 : Fin 11)⟩, .inr ⟨(true,false),(9 : Fin 11)⟩, .inr ⟨(true,false),(10 : Fin 11)⟩]).get

def g1910 : Edges 15 := [(0,1), (0,9), (0,14), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (10,9), (10,11), (10,12), (10,13)]

def g1911 : Edges 14 := [(0,1), (0,8), (0,13), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (9,8), (9,10), (9,11), (9,12)]

noncomputable def middle262grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0]).get

def g1912 : Edges 13 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (8,7), (8,9), (8,10), (8,11)]

def g1913 : Edges 7 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0)]

def g1914 : Edges 6 := [(1,0), (1,2), (1,3), (1,4)]

def g1915 : Edges 13 := [(0,7), (0,12), (1,2), (3,2), (4,2), (5,2), (8,7), (8,9), (8,10), (8,11)]

def g1916 : Edges 15 := [(0,1), (0,9), (0,14), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (10,9), (10,11), (10,12), (10,13)]

noncomputable def middle263grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0]).get

def g1917 : Edges 14 := [(0,8), (0,13), (1,2), (3,2), (4,2), (5,2), (7,6), (9,8), (9,10), (9,11), (9,12)]

def g1918 : Edges 7 := [(0,1), (2,1), (3,1), (4,1), (6,5)]

def g1919 : Edges 14 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (9,8), (9,10), (9,11), (9,12)]

def g1920 : Edges 8 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6)]

noncomputable def middle264grade : Fin 8 → ℕ := ([0, 0, 6, 0, 0, 0, 0, 0]).get

def g1921 : Edges 7 := [(2,1), (3,1), (4,1), (5,0), (6,5)]

def g1922 : Edges 7 := [(1,0), (5,0), (6,5)]

def g1923 : Edges 15 := [(0,1), (0,14), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (8,9), (10,11), (10,12), (10,13)]

def g1924 : Edges 11 := [(0,1), (0,10), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (8,9)]

def g1925 : Edges 10 := [(0,9), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8)]

def g1926 : Edges 5 := [(0,1), (2,1), (3,1), (4,1)]

def g1927 : Edges 5 := [(0,4), (2,1), (2,3)]

def g1928 : Edges 15 := [(0,1), (0,10), (0,14), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (8,9)]

def g1929 : Edges 12 := [(0,1), (0,10), (0,11), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (8,9)]

def g1930 : Edges 8 := [(0,1), (2,1), (3,1), (4,1), (6,5), (6,7)]

noncomputable def a65roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 2 8 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 8)⟩, .inr ⟨(true,false),(1 : Fin 8)⟩, .inr ⟨(true,false),(2 : Fin 8)⟩, .inr ⟨(true,false),(3 : Fin 8)⟩, .inr ⟨(true,false),(4 : Fin 8)⟩, .inr ⟨(true,false),(5 : Fin 8)⟩, .inr ⟨(true,false),(6 : Fin 8)⟩, .inr ⟨(true,false),(7 : Fin 8)⟩, .inr ⟨(false,true),(0 : Fin 2)⟩, .inr ⟨(false,true),(1 : Fin 2)⟩]).get

def g1931 : Edges 8 := [(0,6), (0,7), (1,2), (3,2), (4,2), (5,2)]

noncomputable def a66roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 8 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 8)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 8)⟩, .inr ⟨(true,false),(2 : Fin 8)⟩, .inr ⟨(true,false),(3 : Fin 8)⟩, .inr ⟨(true,false),(4 : Fin 8)⟩, .inr ⟨(true,false),(5 : Fin 8)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(6 : Fin 8)⟩, .inr ⟨(true,false),(7 : Fin 8)⟩]).get

def g1932 : Edges 15 := [(0,1), (0,10), (0,14), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (8,9), (11,10), (11,12), (11,13)]

noncomputable def middle265grade : Fin 15 → ℕ := ([14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g1933 : Edges 14 := [(0,9), (0,13), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (10,9), (10,11), (10,12)]

def g1934 : Edges 6 := [(0,1), (0,5), (2,1), (2,3), (2,4)]

def g1935 : Edges 14 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (7,8), (10,9), (10,11), (10,12)]

def g1936 : Edges 9 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (7,8)]

def g1937 : Edges 5 := [(1,0), (1,2), (1,3)]

def g1938 : Edges 15 := [(0,1), (0,10), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (8,9), (11,10), (11,12), (11,13), (11,14)]

noncomputable def middle266grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0]).get

def g1939 : Edges 14 := [(0,9), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (10,9), (10,11), (10,12), (10,13)]

def g1940 : Edges 14 := [(1,0), (1,2), (3,2), (4,2), (5,2), (6,0), (7,6), (7,8), (10,9), (10,11), (10,12), (10,13)]

def g1941 : Edges 15 := [(0,9), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (10,9), (10,11), (10,12), (10,13), (14,0)]

def g1942 : Edges 15 := [(0,1), (0,9), (3,2), (4,2), (5,2), (6,1), (7,6), (7,8), (10,9), (10,11), (10,12), (10,13), (14,0)]

def g1943 : Edges 15 := [(0,1), (0,9), (2,1), (6,1), (7,6), (7,8), (10,9), (10,11), (10,12), (10,13), (14,0)]

def g1944 : Edges 12 := [(0,1), (0,6), (2,1), (3,1), (4,3), (4,5), (7,6), (7,8), (7,9), (7,10), (11,0)]

def g1945 : Edges 10 := [(1,0), (2,0), (3,2), (3,4), (6,5), (6,7), (6,8), (6,9)]

def g1946 : Edges 11 := [(0,1), (0,5), (2,1), (3,2), (3,4), (6,5), (6,7), (6,8), (6,9), (10,0)]

def g1947 : Edges 15 := [(0,1), (0,9), (2,1), (2,3), (4,3), (5,3), (6,1), (7,6), (7,8), (10,9), (10,11), (10,12), (10,13), (14,0)]

def g1948 : Edges 7 := [(0,1), (2,1), (3,1), (5,4), (5,6)]

noncomputable def a67roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 1 5 7 0) p)) :=
  ([.inl false, .inl true, .inr ⟨(true,false),(0 : Fin 7)⟩, .inr ⟨(true,false),(1 : Fin 7)⟩, .inr ⟨(true,false),(2 : Fin 7)⟩, .inr ⟨(true,false),(3 : Fin 7)⟩, .inr ⟨(true,false),(4 : Fin 7)⟩, .inr ⟨(true,false),(5 : Fin 7)⟩, .inr ⟨(true,false),(6 : Fin 7)⟩, .inr ⟨(false,true),(0 : Fin 5)⟩, .inr ⟨(false,true),(1 : Fin 5)⟩, .inr ⟨(false,true),(2 : Fin 5)⟩, .inr ⟨(false,true),(3 : Fin 5)⟩, .inr ⟨(false,true),(4 : Fin 5)⟩, .inr ⟨(false,false),(0 : Fin 1)⟩]).get

def g1949 : Edges 10 := [(0,4), (2,1), (2,3), (5,4), (5,6), (5,7), (5,8), (9,0)]

noncomputable def a68roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 10 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 10)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(1 : Fin 10)⟩, .inr ⟨(true,false),(2 : Fin 10)⟩, .inr ⟨(true,false),(3 : Fin 10)⟩, .inr ⟨(true,false),(4 : Fin 10)⟩, .inr ⟨(true,false),(5 : Fin 10)⟩, .inr ⟨(true,false),(6 : Fin 10)⟩, .inr ⟨(true,false),(7 : Fin 10)⟩, .inr ⟨(true,false),(8 : Fin 10)⟩, .inr ⟨(true,false),(9 : Fin 10)⟩]).get

def g1950 : Edges 15 := [(0,1), (0,9), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (10,9), (10,11), (10,12), (10,13), (14,0)]

def g1951 : Edges 14 := [(0,1), (0,8), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (9,8), (9,10), (9,11), (9,12), (13,0)]

noncomputable def middle267grade : Fin 14 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0]).get

def g1952 : Edges 13 := [(0,7), (1,2), (3,2), (4,2), (5,2), (8,7), (8,9), (8,10), (8,11), (12,0)]

def g1953 : Edges 13 := [(0,1), (0,7), (3,2), (4,2), (5,2), (6,1), (8,7), (8,9), (8,10), (8,11), (12,0)]

def g1954 : Edges 9 := [(0,1), (0,3), (2,1), (4,3), (4,5), (4,6), (4,7), (8,0)]

def g1955 : Edges 15 := [(0,1), (0,9), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (10,9), (10,11), (10,12), (10,13), (14,0)]

def g1956 : Edges 15 := [(0,14), (1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (7,8), (9,0), (9,10), (11,10), (12,10), (13,10)]

noncomputable def middle268grade : Fin 15 → ℕ := ([0, 0, 0, 0, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 0]).get

def g1957 : Edges 14 := [(0,8), (1,2), (3,2), (4,2), (5,2), (7,6), (9,8), (9,10), (9,11), (9,12), (13,0)]

def g1958 : Edges 14 := [(0,1), (0,8), (3,2), (4,2), (5,2), (6,1), (7,6), (9,8), (9,10), (9,11), (9,12), (13,0)]

def g1959 : Edges 10 := [(0,1), (0,4), (2,1), (3,2), (5,4), (5,6), (5,7), (5,8), (9,0)]

noncomputable def middle269grade : Fin 10 → ℕ := ([0, 0, 0, 0, 0, 7, 0, 0, 0, 0]).get

def g1960 : Edges 8 := [(1,0), (2,1), (4,3), (4,5), (4,6), (4,7)]

def g1961 : Edges 9 := [(0,1), (2,1), (3,2), (4,5), (4,6), (4,7), (8,0)]

def g1962 : Edges 15 := [(0,1), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (8,9), (10,11), (10,12), (10,13), (14,0)]

def g1963 : Edges 11 := [(0,1), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (8,9), (10,0)]

def g1964 : Edges 10 := [(0,1), (3,2), (4,2), (5,2), (6,1), (7,6), (7,8), (9,0)]

def g1965 : Edges 6 := [(0,1), (2,1), (3,2), (3,4), (5,0)]

def g1966 : Edges 5 := [(0,1), (2,1), (4,0)]

def g1967 : Edges 7 := [(1,2), (3,2), (4,2), (5,2), (6,0)]

noncomputable def a69roles : Fin 11 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 2 0 7 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 7)⟩, .inl true, .inr ⟨(true,false),(1 : Fin 7)⟩, .inr ⟨(true,false),(2 : Fin 7)⟩, .inr ⟨(true,false),(3 : Fin 7)⟩, .inr ⟨(true,false),(4 : Fin 7)⟩, .inr ⟨(true,false),(5 : Fin 7)⟩, .inl false, .inr ⟨(false,false),(0 : Fin 2)⟩, .inr ⟨(false,false),(1 : Fin 2)⟩, .inr ⟨(true,false),(6 : Fin 7)⟩]).get

def g1968 : Edges 15 := [(0,1), (0,10), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (8,9), (14,0)]

def g1969 : Edges 12 := [(0,1), (0,10), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (8,9), (11,0)]

noncomputable def middle270grade : Fin 12 → ℕ := ([0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g1970 : Edges 11 := [(0,9), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (10,0)]

def g1971 : Edges 6 := [(0,4), (2,1), (2,3), (5,0)]

def g1972 : Edges 11 := [(0,1), (0,9), (3,2), (4,2), (5,2), (6,1), (7,6), (7,8), (10,0)]

def g1973 : Edges 7 := [(0,1), (0,5), (2,1), (3,2), (3,4), (6,0)]

def g1974 : Edges 6 := [(0,1), (0,4), (2,1), (5,0)]

def g1975 : Edges 15 := [(0,1), (0,10), (2,1), (2,3), (4,3), (5,3), (6,3), (7,1), (8,7), (8,9), (11,10), (11,12), (11,13), (14,0)]

noncomputable def middle271grade : Fin 15 → ℕ := ([0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g1976 : Edges 14 := [(0,9), (1,2), (3,2), (4,2), (5,2), (7,6), (7,8), (10,9), (10,11), (10,12), (13,0)]

def g1977 : Edges 14 := [(0,1), (0,9), (3,2), (4,2), (5,2), (6,1), (7,6), (7,8), (10,9), (10,11), (10,12), (13,0)]

def g1978 : Edges 10 := [(0,1), (0,5), (2,1), (3,2), (3,4), (6,5), (6,7), (6,8), (9,0)]

def g1979 : Edges 8 := [(1,0), (2,1), (2,3), (5,4), (5,6), (5,7)]

def g1980 : Edges 9 := [(0,1), (0,4), (2,1), (5,4), (5,6), (5,7), (8,0)]

def g1981 : Edges 8 := [(0,1), (0,3), (2,1), (4,3), (4,5), (4,6), (7,0)]

def g1982 : Edges 7 := [(0,1), (0,2), (3,2), (3,4), (3,5), (6,0)]

def g1983 : Edges 15 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,8), (7,12), (8,9), (10,9), (11,9), (13,12), (14,12)]

def g1984 : Edges 15 := [(2,1), (2,3), (2,4), (2,5), (7,0), (7,8), (7,12), (8,9), (10,9), (11,9), (13,12), (14,12)]

def g1985 : Edges 15 := [(1,0), (1,6), (2,3), (2,4), (2,5), (7,0), (7,8), (7,12), (8,9), (10,9), (11,9), (13,12), (14,12)]

def g1986 : Edges 11 := [(1,0), (1,2), (3,0), (3,4), (3,8), (4,5), (6,5), (7,5), (9,8), (10,8)]

noncomputable def a70roles : Fin 11 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 7 2 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 7)⟩, .inr ⟨(false,true),(1 : Fin 7)⟩, .inr ⟨(false,true),(2 : Fin 7)⟩, .inr ⟨(false,true),(3 : Fin 7)⟩, .inr ⟨(false,true),(4 : Fin 7)⟩, .inr ⟨(false,true),(5 : Fin 7)⟩, .inr ⟨(false,true),(6 : Fin 7)⟩]).get

def g1987 : Edges 15 := [(1,0), (1,2), (1,6), (7,0), (7,8), (7,12), (8,9), (10,9), (11,9), (13,12), (14,12)]

def g1988 : Edges 12 := [(1,0), (1,2), (1,3), (4,0), (4,5), (4,9), (5,6), (7,6), (8,6), (10,9), (11,9)]

def g1989 : Edges 8 := [(1,0), (1,2), (1,3), (4,5), (6,5), (7,5)]

noncomputable def a71roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 8 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 8)⟩, .inr ⟨(false,true),(1 : Fin 8)⟩, .inr ⟨(false,true),(2 : Fin 8)⟩, .inr ⟨(false,true),(3 : Fin 8)⟩, .inl false, .inr ⟨(false,true),(4 : Fin 8)⟩, .inr ⟨(false,true),(5 : Fin 8)⟩, .inr ⟨(false,true),(6 : Fin 8)⟩, .inr ⟨(false,true),(7 : Fin 8)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩]).get

def g1990 : Edges 15 := [(1,0), (1,2), (1,6), (3,2), (3,4), (3,5), (7,0), (7,8), (7,12), (8,9), (10,9), (11,9), (13,12), (14,12)]

def g1991 : Edges 11 := [(1,0), (1,2), (1,6), (3,2), (3,4), (3,5), (7,8), (9,8), (10,8)]

def g1992 : Edges 7 := [(1,0), (1,2), (1,6), (3,2), (3,4), (3,5)]

def g1993 : Edges 6 := [(2,1), (2,3), (2,4)]

noncomputable def a72roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 11)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩]).get

noncomputable def site215330812v7 : LeafCertificates.Entry :=
  ⟨"c16-215330812",PortBatch.entry215330812.tree,7,true,12,LeafCertificates.tail PortBatch.entry215330812.tree 7 true g115 28 12
    (by exact @PortBatch.case215330812) (by exact @boundg115) (by decide) {7,1}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g1994 : Edges 15 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (8,9), (10,9), (11,9), (13,12), (14,12)]

def g1995 : Edges 15 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (8,0), (8,9), (8,12), (13,12), (14,12)]

def g1996 : Edges 13 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (8,0), (8,9), (8,10), (11,10), (12,10)]

noncomputable def middle272grade : Fin 13 → ℕ := ([0, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g1997 : Edges 12 := [(2,1), (2,3), (2,4), (2,5), (7,0), (7,8), (7,9), (10,9), (11,9)]

def g1998 : Edges 6 := [(1,0), (1,2), (1,3), (4,3), (5,3)]

def g1999 : Edges 12 := [(1,0), (1,6), (2,3), (2,4), (2,5), (7,0), (7,8), (7,9), (10,9), (11,9)]

def g2000 : Edges 8 := [(1,0), (1,2), (3,0), (3,4), (3,5), (6,5), (7,5)]

def g2001 : Edges 15 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (8,0), (8,9), (8,12), (9,10), (11,10), (13,12), (14,12)]

noncomputable def middle273grade : Fin 15 → ℕ := ([0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]).get

def g2002 : Edges 14 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (8,9), (10,9), (12,11), (13,11)]

def g2003 : Edges 8 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6)]

def g2004 : Edges 14 := [(1,0), (1,6), (2,3), (2,4), (2,5), (7,0), (7,8), (7,11), (8,9), (10,9), (12,11), (13,11)]

def g2005 : Edges 10 := [(1,0), (1,2), (3,0), (3,4), (3,7), (4,5), (6,5), (8,7), (9,7)]

def g2006 : Edges 9 := [(1,0), (1,2), (3,0), (3,4), (4,5), (6,5)]

def g2007 : Edges 7 := [(1,0), (1,2), (3,0), (3,4), (4,5), (6,5)]

noncomputable def a73roles : Fin 10 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 6 0 2) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 6)⟩, .inr ⟨(false,true),(1 : Fin 6)⟩, .inr ⟨(false,true),(2 : Fin 6)⟩, .inl false, .inl true, .inr ⟨(true,true),(0 : Fin 2)⟩, .inr ⟨(true,true),(1 : Fin 2)⟩, .inr ⟨(false,true),(3 : Fin 6)⟩, .inr ⟨(false,true),(4 : Fin 6)⟩, .inr ⟨(false,true),(5 : Fin 6)⟩]).get

def g2008 : Edges 15 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (8,0), (8,9), (9,10), (11,10), (12,10)]

def g2009 : Edges 13 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (8,0), (8,9), (9,10), (11,10), (12,10)]

def g2010 : Edges 8 := [(1,0), (1,2), (3,0), (3,4), (4,5), (6,5), (7,5)]

def g2011 : Edges 7 := [(0,1), (2,3), (3,4), (5,4), (6,4)]

noncomputable def a74roles : Fin 13 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 3 8 0) p)) :=
  ([.inr ⟨(true,false),(0 : Fin 8)⟩, .inr ⟨(true,false),(1 : Fin 8)⟩, .inl true, .inl false, .inr ⟨(false,true),(0 : Fin 3)⟩, .inr ⟨(false,true),(1 : Fin 3)⟩, .inr ⟨(false,true),(2 : Fin 3)⟩, .inr ⟨(true,false),(2 : Fin 8)⟩, .inr ⟨(true,false),(3 : Fin 8)⟩, .inr ⟨(true,false),(4 : Fin 8)⟩, .inr ⟨(true,false),(5 : Fin 8)⟩, .inr ⟨(true,false),(6 : Fin 8)⟩, .inr ⟨(true,false),(7 : Fin 8)⟩]).get

def g2012 : Edges 15 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (8,0), (8,9), (8,13), (9,10), (11,10), (12,10), (14,13)]

def g2013 : Edges 14 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (8,9), (10,9), (11,9), (13,12)]

def g2014 : Edges 15 := [(0,1), (0,6), (2,1), (2,3), (2,4), (2,5), (7,8), (7,12), (9,8), (9,10), (9,11), (13,12), (14,12)]

def g2015 : Edges 15 := [(2,1), (2,3), (2,4), (2,5), (7,0), (7,8), (7,12), (9,8), (9,10), (9,11), (13,12), (14,12)]

def g2016 : Edges 15 := [(1,0), (1,6), (2,3), (2,4), (2,5), (7,0), (7,8), (7,12), (9,8), (9,10), (9,11), (13,12), (14,12)]

def g2017 : Edges 11 := [(1,0), (1,2), (3,0), (3,4), (3,8), (5,4), (5,6), (5,7), (9,8), (10,8)]

noncomputable def a75roles : Fin 11 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 7 2 0) p)) :=
  ([.inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩, .inl false, .inr ⟨(false,true),(0 : Fin 7)⟩, .inr ⟨(false,true),(1 : Fin 7)⟩, .inr ⟨(false,true),(2 : Fin 7)⟩, .inr ⟨(false,true),(3 : Fin 7)⟩, .inr ⟨(false,true),(4 : Fin 7)⟩, .inr ⟨(false,true),(5 : Fin 7)⟩, .inr ⟨(false,true),(6 : Fin 7)⟩]).get

def g2018 : Edges 15 := [(1,0), (1,2), (1,6), (7,0), (7,8), (7,12), (9,8), (9,10), (9,11), (13,12), (14,12)]

def g2019 : Edges 12 := [(1,0), (1,2), (1,3), (4,0), (4,5), (4,9), (6,5), (6,7), (6,8), (10,9), (11,9)]

def g2020 : Edges 8 := [(1,0), (1,2), (1,3), (5,4), (5,6), (5,7)]

noncomputable def a76roles : Fin 12 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 8 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 8)⟩, .inr ⟨(false,true),(1 : Fin 8)⟩, .inr ⟨(false,true),(2 : Fin 8)⟩, .inr ⟨(false,true),(3 : Fin 8)⟩, .inl false, .inr ⟨(false,true),(4 : Fin 8)⟩, .inr ⟨(false,true),(5 : Fin 8)⟩, .inr ⟨(false,true),(6 : Fin 8)⟩, .inr ⟨(false,true),(7 : Fin 8)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩]).get

def g2021 : Edges 15 := [(1,0), (1,2), (1,6), (3,2), (3,4), (3,5), (7,0), (7,8), (7,12), (9,8), (9,10), (9,11), (13,12), (14,12)]

def g2022 : Edges 11 := [(1,0), (1,2), (1,6), (3,2), (3,4), (3,5), (8,7), (8,9), (8,10)]

noncomputable def a77roles : Fin 15 → AdaptiveReserve.Nodes (fun p => Fin ((PortOrder.four 0 11 2 0) p)) :=
  ([.inr ⟨(false,true),(0 : Fin 11)⟩, .inr ⟨(false,true),(1 : Fin 11)⟩, .inr ⟨(false,true),(2 : Fin 11)⟩, .inr ⟨(false,true),(3 : Fin 11)⟩, .inr ⟨(false,true),(4 : Fin 11)⟩, .inr ⟨(false,true),(5 : Fin 11)⟩, .inr ⟨(false,true),(6 : Fin 11)⟩, .inl false, .inr ⟨(false,true),(7 : Fin 11)⟩, .inr ⟨(false,true),(8 : Fin 11)⟩, .inr ⟨(false,true),(9 : Fin 11)⟩, .inr ⟨(false,true),(10 : Fin 11)⟩, .inl true, .inr ⟨(true,false),(0 : Fin 2)⟩, .inr ⟨(true,false),(1 : Fin 2)⟩]).get

noncomputable def site215330815v7 : LeafCertificates.Entry :=
  ⟨"c16-215330815",PortBatch.entry215330815.tree,7,true,12,LeafCertificates.tail PortBatch.entry215330815.tree 7 true g155 28 12
    (by exact @PortBatch.case215330815) (by exact @boundg155) (by decide) {7,1}
    (by unfold MixedBrooms.Attachment.Graft.orient; decide) (by decide)⟩

def g2023 : Edges 15 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (9,8), (9,10), (9,11), (13,12), (14,12)]

def g2024 : Edges 15 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (8,0), (8,12), (9,10), (9,11), (13,12), (14,12)]

def g2025 : Edges 12 := [(1,0), (1,2), (1,7), (3,2), (3,4), (3,5), (3,6), (8,0), (8,9), (10,9), (11,9)]

noncomputable def middle274grade : Fin 12 → ℕ := ([0, 0, 0, 11, 0, 0, 0, 0, 0, 0, 0, 0]).get

end SumnerLocal.ThreeArmBounds.Pivot.PureSites
