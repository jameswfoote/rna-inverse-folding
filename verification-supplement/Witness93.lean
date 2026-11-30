import IntervalCertificate
namespace RNA.Witness93
open RNA.Folding RNA.Certificate
set_option maxHeartbeats 0
set_option maxRecDepth 32768
/-- The explicit clause word and its target in printed branch order. -/
def sites : Array Site := #[(.A,.op),(.A,.op),(.C,.op),(.A,.dot),(.C,.op),(.C,.op),(.A,.op),(.A,.op),(.A,.op),(.A,.op),(.C,.dot),(.U,.cl),(.C,.dot),(.U,.cl),(.C,.dot),(.U,.cl),(.C,.dot),(.U,.cl),(.C,.op),(.U,.dot),(.U,.dot),(.G,.cl),(.U,.op),(.G,.dot),(.A,.cl),(.G,.cl),(.A,.dot),(.G,.cl),(.G,.cl),(.U,.cl),(.U,.cl),(.C,.op),(.C,.op),(.C,.op),(.A,.dot),(.C,.op),(.C,.op),(.A,.op),(.A,.op),(.A,.op),(.A,.op),(.C,.dot),(.U,.cl),(.C,.dot),(.U,.cl),(.C,.dot),(.U,.cl),(.C,.dot),(.U,.cl),(.C,.op),(.U,.dot),(.U,.dot),(.G,.cl),(.U,.op),(.G,.dot),(.A,.cl),(.G,.cl),(.A,.dot),(.G,.cl),(.G,.cl),(.G,.cl),(.G,.cl),(.U,.op),(.G,.op),(.G,.op),(.A,.dot),(.G,.op),(.G,.op),(.A,.op),(.A,.op),(.A,.op),(.A,.op),(.G,.dot),(.U,.cl),(.G,.dot),(.U,.cl),(.G,.dot),(.U,.cl),(.G,.dot),(.U,.cl),(.G,.op),(.U,.dot),(.U,.dot),(.C,.cl),(.U,.op),(.C,.dot),(.A,.cl),(.C,.cl),(.A,.dot),(.C,.cl),(.C,.cl),(.C,.cl),(.A,.cl)]
def site (i : Nat) := sites[i]?.getD (.A,.dot)
def row0 : Array Nat := #[0,1,2,3,3,4,5,6,7,8,9,9,104,104,197,197,290,290,383,384,478,572,573,667,669,670,671,671,763,848,941,1034,1035,1036,1037,1040,1055,1056,1058,1060,1063,1066,1155,1248,1250,1343,1346,1439,1442,1535,1536,1629,1631,1632,1724,1815,1816,1817,1821,1905,1908,1983,2068,2105,2199,2200,2200,2276,2277,2280,2283,2284,2285,2301,2394,2488,2581,2587,2680,2682,2775,2776,2870,2963,2964,2965,2965,3058,3059,3062,3063,3064,3065,3102]
def row1 : Array Nat := #[0,1,2,2,3,4,5,6,7,8,8,103,103,196,196,289,289,382,383,477,571,572,666,668,669,670,670,762,847,940,955,956,957,959,1039,1054,1055,1057,1059,1062,1065,1154,1158,1249,1251,1345,1347,1441,1442,1534,1536,1628,1629,1722,1814,1815,1816,1816,1904,1907,1917,2008,2104,2198,2199,2199,2273,2274,2279,2282,2283,2284,2300,2393,2487,2580,2586,2679,2681,2774,2775,2868,2868,2869,2870,2871,2965,2966,3060,3062,3063,3064,3066]
def row2 : Array Nat := #[0,1,1,2,3,4,5,6,7,7,102,102,195,195,288,288,381,382,476,478,571,573,667,668,669,669,761,846,861,864,865,866,958,960,961,962,1056,1058,1061,1064,1064,1157,1157,1250,1252,1346,1348,1439,1441,1533,1534,1627,1719,1813,1814,1815,1815,1903,1906,1916,2007,2103,2197,2198,2198,2272,2273,2274,2281,2282,2283,2299,2392,2486,2491,2585,2586,2680,2681,2773,2773,2773,2775,2785,2864,2872,2930,2968,2969,3043,3056,3065]
def row3 : Array Nat := #[0,0,1,2,3,4,5,6,6,101,101,194,194,287,287,380,381,475,477,478,572,572,573,664,667,752,765,860,863,864,865,866,959,960,961,1055,1057,1060,1063,1063,1156,1156,1249,1251,1342,1347,1422,1440,1441,1533,1622,1718,1718,1719,1809,1809,1812,1822,1913,2006,2102,2103,2177,2177,2178,2200,2201,2202,2203,2204,2296,2391,2395,2490,2490,2585,2585,2678,2679,2772,2772,2773,2784,2784,2869,2872,2964,2968,2969,3042,3043]
def row4 : Array Nat := #[0,1,2,3,4,5,6,6,99,99,192,192,285,285,378,379,381,383,476,477,571,572,664,664,752,765,768,861,862,863,864,867,948,956,962,1055,1058,1061,1061,1154,1154,1247,1247,1250,1327,1343,1345,1437,1529,1622,1623,1717,1718,1809,1809,1812,1820,1913,2006,2007,2083,2177,2177,2178,2200,2201,2202,2203,2204,2296,2301,2395,2396,2490,2491,2583,2584,2676,2676,2687,2688,2782,2782,2783,2841,2873,2929,2950,3035,3040]
def row5 : Array Nat := #[0,1,2,3,4,5,5,98,98,191,191,284,284,377,378,380,382,475,476,569,570,658,658,671,764,767,860,861,862,863,866,867,950,961,1054,1057,1060,1060,1153,1153,1246,1246,1248,1251,1341,1344,1435,1528,1621,1622,1627,1715,1716,1718,1726,1819,1912,1917,1988,2082,2083,2083,2105,2196,2197,2199,2200,2201,2207,2300,2394,2395,2487,2488,2580,2581,2673,2674,2686,2687,2781,2781,2782,2783,2872,2873,2928,2951,2969]
def row6 : Array Nat := #[0,1,2,3,4,4,97,97,190,190,283,283,376,377,379,381,470,474,475,564,572,575,670,673,766,859,860,861,862,865,866,867,959,1053,1056,1059,1059,1152,1152,1245,1245,1247,1249,1338,1342,1433,1527,1528,1532,1532,1622,1627,1630,1725,1818,1823,1893,1987,1988,2007,2010,2101,2102,2105,2108,2109,2110,2206,2299,2299,2392,2392,2485,2485,2578,2579,2673,2685,2686,2780,2780,2781,2782,2865,2872,2873,2927,2957]
def row7 : Array Nat := #[0,1,2,3,3,96,96,189,189,282,282,283,284,286,288,379,381,474,476,571,574,669,672,765,858,859,860,861,864,865,866,869,961,1055,1058,1058,1151,1151,1153,1153,1244,1244,1337,1338,1432,1436,1437,1525,1527,1531,1621,1629,1724,1817,1822,1892,1986,1987,2006,2009,2100,2101,2104,2107,2108,2109,2205,2298,2298,2391,2391,2484,2484,2577,2578,2590,2684,2685,2687,2687,2779,2780,2782,2871,2872,2926,2927]
def row8 : Array Nat := #[0,1,2,2,95,95,188,188,189,189,190,191,193,195,286,288,383,475,570,573,668,671,764,857,858,859,860,863,864,865,868,869,963,1057,1057,1059,1059,1150,1150,1243,1243,1336,1337,1341,1343,1430,1435,1526,1528,1620,1623,1713,1728,1821,1891,1918,1919,2005,2008,2099,2100,2103,2106,2107,2108,2204,2297,2297,2390,2390,2483,2483,2494,2495,2589,2591,2592,2682,2682,2686,2772,2781,2870,2871,2872,2925]
def row9 : Array Nat := #[0,1,1,94,94,95,95,96,96,97,98,100,100,193,195,290,384,479,572,667,670,763,764,765,766,767,862,863,864,867,868,870,965,965,966,1056,1059,1149,1152,1242,1245,1246,1248,1249,1340,1344,1435,1527,1532,1622,1628,1636,1730,1823,1827,1828,1914,2007,2018,2022,2102,2105,2106,2107,2203,2296,2296,2389,2389,2400,2400,2493,2494,2496,2496,2587,2589,2592,2681,2771,2774,2869,2870,2871,2873]
def row10 : Array Nat := #[0,0,1,1,2,2,3,3,4,5,5,5,100,101,197,291,386,481,576,669,670,671,674,675,676,769,772,773,866,867,868,872,872,962,965,1055,1058,1148,1151,1152,1153,1154,1154,1249,1250,1344,1436,1531,1532,1627,1630,1638,1732,1733,1827,1829,1916,2012,2021,2022,2104,2105,2106,2202,2203,2295,2296,2306,2307,2399,2400,2401,2401,2402,2494,2495,2581,2593,2678,2773,2776,2777,2779,2872]
def row11 : Array Nat := #[0,1,1,2,2,3,3,4,5,5,5,100,101,197,291,386,481,574,575,576,577,672,675,676,769,770,773,866,867,868,872,872,962,963,1055,1056,1148,1149,1150,1153,1154,1154,1247,1248,1342,1436,1437,1532,1535,1543,1637,1730,1731,1733,1821,1916,1925,1926,2021,2022,2105,2106,2108,2199,2201,2210,2211,2303,2304,2305,2306,2307,2309,2400,2402,2495,2588,2592,2679,2772,2775,2776,2869]
def row12 : Array Nat := #[0,0,1,1,2,2,3,4,4,4,99,100,196,290,385,478,573,574,575,576,671,672,673,674,769,770,771,772,776,871,871,872,962,963,1055,1056,1148,1149,1150,1153,1153,1246,1247,1341,1342,1436,1440,1531,1542,1636,1729,1730,1732,1820,1828,1924,1925,1926,2009,2010,2011,2107,2108,2200,2201,2210,2211,2303,2304,2305,2305,2306,2399,2400,2493,2497,2583,2678,2681,2771,2774,2777]
def row13 : Array Nat := #[0,1,1,2,2,3,4,4,4,99,100,196,290,383,478,479,480,481,482,577,672,673,674,675,770,771,772,776,871,871,872,872,960,964,1053,1057,1146,1150,1151,1151,1243,1245,1339,1341,1342,1436,1447,1541,1634,1635,1636,1724,1733,1828,1829,1830,1925,1926,2010,2011,2016,2104,2106,2114,2114,2207,2207,2208,2209,2211,2213,2304,2306,2399,2492,2496,2586,2677,2680,2771,2774]
def row14 : Array Nat := #[0,0,1,1,2,3,3,3,98,99,195,287,382,383,478,479,480,481,576,577,578,579,674,675,676,680,775,869,869,870,870,871,960,963,1053,1056,1057,1150,1150,1154,1243,1246,1248,1340,1350,1445,1540,1633,1634,1635,1637,1732,1732,1828,1829,1830,1914,1915,1919,2015,2016,2105,2106,2113,2114,2206,2207,2208,2208,2210,2303,2304,2397,2400,2490,2583,2589,2676,2679,2685]
def row15 : Array Nat := #[0,1,1,2,3,3,3,98,99,193,287,288,383,384,385,386,387,482,577,578,579,580,675,676,680,775,869,869,870,870,871,871,958,964,1051,1057,1059,1059,1148,1150,1244,1245,1255,1350,1445,1538,1539,1540,1541,1636,1637,1732,1733,1734,1828,1829,1915,1919,1921,2009,2014,2017,2017,2110,2110,2111,2118,2118,2118,2208,2210,2303,2397,2399,2492,2582,2588,2676,2679]
def row16 : Array Nat := #[0,0,1,2,2,2,97,98,192,193,287,287,382,384,385,386,480,481,483,574,578,579,584,679,773,774,774,867,867,868,868,871,957,964,966,1058,1058,1059,1148,1150,1157,1252,1345,1440,1535,1538,1539,1540,1635,1636,1636,1731,1732,1733,1819,1823,1824,1920,1921,2013,2014,2016,2017,2109,2110,2117,2117,2117,2206,2208,2302,2303,2396,2491,2494,2582,2583,2590]
def row17 : Array Nat := #[0,1,2,2,2,95,96,98,192,193,287,289,290,291,292,387,481,482,574,575,579,584,679,773,774,774,867,867,868,868,869,871,955,964,964,964,1052,1054,1148,1157,1252,1345,1440,1443,1444,1445,1539,1540,1541,1635,1636,1637,1731,1732,1823,1824,1824,1917,1917,1920,2010,2013,2013,2021,2022,2024,2025,2115,2117,2207,2300,2302,2395,2490,2493,2582,2584]
def row18 : Array Nat := #[0,1,1,1,94,95,97,188,191,195,288,289,290,291,386,389,478,485,486,487,583,677,678,679,679,772,772,865,865,866,870,871,963,963,963,967,1052,1060,1152,1247,1250,1345,1438,1441,1442,1444,1538,1539,1625,1634,1635,1636,1727,1728,1729,1823,1824,1916,1917,2009,2010,2010,2011,2020,2021,2023,2109,2114,2205,2296,2299,2394,2397,2486,2489,2581]
def row19 : Array Nat := #[0,0,0,1,2,2,97,98,194,195,196,197,198,293,388,389,484,485,486,582,676,677,678,678,771,771,864,864,865,865,866,873,873,873,962,964,1059,1151,1246,1249,1344,1347,1348,1349,1443,1444,1445,1539,1540,1541,1633,1726,1727,1728,1728,1821,1821,1914,1914,1915,1915,1925,1926,2020,2022,2023,2113,2113,2202,2296,2390,2394,2397,2487,2580]
def row20 : Array Nat := #[0,0,1,2,2,97,98,192,193,194,195,196,291,386,388,484,485,486,580,581,582,583,583,676,676,769,769,862,862,863,873,873,873,960,961,1055,1148,1151,1237,1249,1252,1342,1345,1348,1438,1443,1535,1536,1537,1630,1631,1632,1633,1633,1726,1726,1819,1819,1912,1912,1913,1914,1925,2019,2020,2022,2107,2202,2294,2390,2391,2392,2485,2486]
def row21 : Array Nat := #[0,1,2,2,95,96,98,99,100,193,195,291,386,388,388,483,484,485,486,487,488,583,584,676,677,769,770,862,863,873,873,873,958,960,1053,1056,1141,1154,1157,1247,1250,1338,1345,1438,1439,1532,1533,1534,1535,1536,1537,1538,1538,1631,1631,1724,1724,1817,1817,1910,1911,1914,1924,2018,2019,2107,2200,2294,2294,2297,2378,2391,2393]
def row22 : Array Nat := #[0,1,1,94,95,97,98,99,192,194,290,292,384,387,388,390,484,485,486,487,487,580,584,673,680,766,776,777,869,869,869,871,956,959,1052,1055,1146,1153,1156,1245,1248,1341,1344,1437,1531,1532,1533,1534,1535,1536,1537,1537,1630,1630,1723,1723,1816,1816,1909,1910,1912,1923,2008,2010,2106,2199,2200,2202,2283,2296,2390,2392]
def row23 : Array Nat := #[0,0,1,2,2,3,4,99,193,289,291,292,292,387,389,390,391,392,393,394,487,583,584,679,680,775,776,868,868,868,870,871,958,967,1051,1062,1064,1151,1229,1243,1249,1343,1436,1436,1437,1438,1439,1440,1441,1442,1443,1537,1538,1630,1631,1723,1724,1816,1817,1911,1913,2007,2009,2105,2106,2107,2107,2194,2284,2298,2300]
def row24 : Array Nat := #[0,1,2,2,3,4,99,193,195,196,291,291,293,294,295,296,297,298,393,487,489,583,585,679,679,772,773,866,866,867,868,871,963,966,1058,1061,1063,1149,1227,1248,1249,1342,1343,1435,1436,1438,1439,1440,1441,1441,1536,1536,1630,1630,1723,1723,1816,1817,1819,1912,1914,2009,2010,2011,2099,2099,2189,2203,2295,2296]
def row25 : Array Nat := #[0,1,1,2,3,98,99,194,195,290,290,292,293,294,295,296,297,392,393,488,489,584,585,677,678,770,770,770,772,862,862,871,956,967,1042,1056,1148,1151,1247,1248,1341,1342,1343,1344,1437,1438,1439,1440,1440,1535,1535,1628,1628,1721,1721,1722,1723,1816,1820,1913,1914,2009,2010,2098,2098,2188,2202,2294,2295]
def row26 : Array Nat := #[0,0,1,2,97,98,99,194,195,196,197,292,293,294,295,296,297,392,393,488,488,581,581,674,675,768,768,769,861,861,865,870,960,966,1040,1054,1146,1242,1246,1247,1341,1342,1343,1436,1437,1438,1439,1439,1534,1534,1627,1627,1720,1720,1721,1722,1736,1818,1819,1913,1913,2003,2009,2093,2107,2199,2293,2294]
def row27 : Array Nat := #[0,1,2,3,4,99,194,195,195,197,292,293,294,295,296,297,389,393,482,486,575,579,668,672,672,673,765,767,861,862,864,871,962,1040,1053,1146,1152,1246,1247,1247,1248,1249,1344,1437,1438,1439,1439,1532,1532,1625,1625,1626,1626,1627,1640,1722,1732,1817,1827,1913,1914,2007,2010,2105,2199,2293,2294]
def row28 : Array Nat := #[0,1,2,3,98,99,100,101,196,197,198,199,200,201,296,297,389,390,482,483,575,576,577,577,578,671,672,766,769,860,867,870,960,1038,1051,1057,1151,1245,1246,1247,1248,1343,1436,1437,1438,1438,1531,1531,1624,1624,1625,1625,1626,1627,1720,1722,1731,1817,1819,1911,2006,2009,2104,2198,2201,2202]
def row29 : Array Nat := #[0,1,2,3,4,5,100,101,102,197,198,199,200,200,293,293,386,386,479,479,480,481,483,485,576,578,671,765,768,861,866,869,958,1036,1037,1056,1150,1245,1246,1247,1342,1435,1436,1437,1437,1530,1530,1623,1623,1624,1624,1625,1626,1628,1636,1721,1723,1818,1910,2005,2008,2103,2106,2107,2197]
def row30 : Array Nat := #[0,1,2,3,4,99,100,101,102,103,104,105,105,198,198,291,291,384,384,477,478,480,482,575,576,670,764,765,859,860,864,957,1035,1036,1055,1149,1244,1245,1246,1339,1340,1341,1342,1342,1435,1435,1528,1528,1621,1621,1622,1623,1625,1627,1720,1721,1815,1906,1910,1996,2008,2011,2102,2104]
def row31 : Array Nat := #[0,1,2,3,3,4,5,6,7,8,9,9,104,104,197,197,290,290,383,384,478,480,573,575,669,670,763,763,856,857,949,1034,1035,1054,1148,1148,1242,1243,1244,1245,1246,1247,1248,1340,1343,1433,1436,1526,1529,1619,1622,1623,1625,1717,1720,1811,1812,1900,1900,1913,2006,2009,2068]
def row32 : Array Nat := #[0,1,2,2,3,4,5,6,7,8,8,103,103,196,196,289,289,382,383,477,479,572,574,668,669,762,762,763,855,940,953,959,1053,1147,1147,1148,1149,1150,1151,1152,1153,1154,1248,1249,1341,1342,1434,1435,1527,1528,1622,1624,1625,1719,1720,1721,1811,1814,1899,1912,2005,2006]
def row33 : Array Nat := #[0,1,1,2,3,4,5,6,7,7,102,102,195,195,288,288,381,382,476,478,571,573,667,668,669,669,761,846,859,952,958,1052,1053,1053,1054,1055,1056,1057,1058,1059,1061,1154,1161,1247,1258,1340,1353,1433,1446,1528,1531,1623,1625,1719,1720,1721,1809,1813,1898,1911,1986]
def row34 : Array Nat := #[0,0,1,2,3,4,5,6,6,101,101,194,194,287,287,380,381,475,477,478,572,572,573,664,667,752,765,858,861,957,958,959,959,960,962,963,964,965,966,971,1066,1068,1163,1163,1258,1258,1351,1352,1445,1530,1531,1539,1625,1626,1719,1719,1810,1812,1897,1898]
def row35 : Array Nat := #[0,1,2,3,4,5,6,6,99,99,192,192,285,285,378,379,381,383,476,477,571,572,664,664,752,765,858,861,862,865,959,959,960,962,963,964,965,966,971,1060,1068,1153,1163,1246,1256,1339,1349,1434,1442,1443,1537,1537,1623,1715,1718,1810,1812,1894,1895]
def row36 : Array Nat := #[0,1,2,3,4,5,5,98,98,191,191,284,284,377,378,380,382,475,476,569,570,658,658,671,764,767,768,770,864,865,865,867,872,873,874,875,876,880,973,1067,1068,1160,1161,1253,1254,1346,1347,1441,1442,1536,1536,1537,1624,1625,1719,1811,1813,1815]
def row37 : Array Nat := #[0,1,2,3,4,4,97,97,190,190,283,283,376,377,379,381,470,474,475,564,572,575,670,673,674,675,769,770,771,772,777,779,780,781,782,783,879,972,972,1065,1065,1158,1158,1251,1252,1346,1440,1441,1535,1535,1536,1537,1538,1626,1720,1812,1814]
def row38 : Array Nat := #[0,1,2,3,3,96,96,189,189,282,282,283,284,286,288,379,381,474,476,571,574,669,672,673,674,768,769,770,771,776,778,779,780,781,782,878,971,971,1064,1064,1157,1157,1250,1251,1345,1439,1440,1442,1442,1534,1535,1537,1625,1719,1811,1813]
def row39 : Array Nat := #[0,1,2,2,95,95,188,188,189,189,190,191,193,195,286,288,383,475,570,573,668,671,672,673,767,768,769,770,775,777,778,779,780,781,877,970,970,1063,1063,1156,1156,1249,1250,1344,1346,1347,1437,1437,1441,1529,1536,1624,1718,1810,1812]
def row40 : Array Nat := #[0,1,1,94,94,95,95,96,96,97,98,100,100,193,195,290,384,479,572,667,670,671,672,766,767,768,769,774,776,777,778,779,780,876,969,969,1062,1062,1155,1155,1248,1249,1251,1251,1342,1344,1434,1436,1528,1529,1623,1717,1809,1811]
def row41 : Array Nat := #[0,0,1,1,2,2,3,3,4,5,5,5,100,101,197,291,386,481,576,669,670,671,672,674,676,768,773,775,776,777,778,779,875,876,968,969,1061,1062,1154,1155,1156,1156,1156,1249,1250,1342,1433,1527,1528,1622,1716,1718,1810]
def row42 : Array Nat := #[0,1,1,2,2,3,3,4,5,5,5,100,101,197,291,386,481,574,575,576,577,578,580,582,677,679,681,776,777,778,779,780,872,873,965,966,1058,1059,1060,1061,1062,1064,1155,1157,1250,1342,1433,1528,1529,1622,1716,1810]
def row43 : Array Nat := #[0,0,1,1,2,2,3,4,4,4,99,100,196,290,385,478,573,574,575,576,577,579,581,673,678,680,681,682,683,684,779,780,872,873,965,966,1058,1059,1060,1060,1061,1153,1154,1247,1338,1432,1433,1527,1621,1715,1716]
def row44 : Array Nat := #[0,1,1,2,2,3,4,4,4,99,100,196,290,383,478,479,480,481,482,483,485,487,582,584,585,680,681,682,683,684,776,777,869,870,962,963,964,965,966,968,1059,1061,1154,1247,1338,1433,1434,1527,1621,1715]
def row45 : Array Nat := #[0,0,1,1,2,3,3,3,98,99,195,287,382,383,478,479,480,481,482,484,486,578,583,584,585,586,587,588,683,684,776,777,869,870,962,963,964,964,965,1058,1059,1152,1243,1337,1338,1432,1526,1620,1621]
def row46 : Array Nat := #[0,1,1,2,3,3,3,98,99,193,287,288,383,384,385,386,387,388,390,392,487,488,489,584,585,586,587,589,680,682,773,774,866,867,868,869,870,872,963,965,1058,1151,1243,1338,1339,1432,1526,1619]
def row47 : Array Nat := #[0,0,1,2,2,2,97,98,192,193,287,287,382,384,385,386,387,389,391,483,487,488,489,490,491,492,588,589,681,682,773,774,866,867,868,868,869,962,963,1056,1148,1242,1243,1337,1431,1524,1525]
def row48 : Array Nat := #[0,1,2,2,2,95,96,98,192,193,287,289,290,291,292,293,295,296,391,392,393,488,489,491,492,492,585,585,677,678,770,770,771,772,774,776,867,869,962,1056,1148,1243,1244,1337,1431,1525]
def row49 : Array Nat := #[0,1,1,1,94,95,97,188,191,195,288,289,290,291,292,294,295,388,391,392,393,395,396,397,491,492,584,585,677,678,769,770,771,771,773,866,867,961,1054,1147,1152,1242,1336,1430,1431]
def row50 : Array Nat := #[0,0,0,1,2,2,97,98,194,195,196,197,198,199,200,201,296,297,298,392,394,395,396,396,489,489,582,582,674,674,675,676,678,680,772,773,868,963,1055,1151,1152,1243,1337,1430]
def row51 : Array Nat := #[0,0,1,2,2,97,98,192,193,194,195,196,198,199,200,294,295,296,298,299,300,301,301,394,394,487,487,580,580,672,673,675,677,771,772,868,963,1055,1151,1152,1241,1335,1336]
def row52 : Array Nat := #[0,1,2,2,95,96,98,99,100,101,102,196,197,198,200,201,202,203,204,205,206,206,299,299,392,392,485,485,578,579,673,676,771,772,868,961,1055,1055,1058,1147,1241,1242]
def row53 : Array Nat := #[0,1,1,94,95,97,98,99,100,101,195,196,197,199,200,201,202,203,204,205,205,298,298,391,391,484,484,577,578,672,675,770,771,867,960,961,963,1052,1146,1240,1241]
def row54 : Array Nat := #[0,0,1,2,2,3,4,5,6,102,103,104,104,105,106,107,108,109,110,110,205,205,299,299,392,392,485,486,580,674,769,770,866,867,868,868,960,1053,1146,1147]
def row55 : Array Nat := #[0,1,2,2,3,4,5,6,102,103,104,104,105,106,107,108,109,110,110,205,205,299,299,392,392,485,486,580,674,675,770,771,772,865,865,958,1051,1145,1146]
def row56 : Array Nat := #[0,1,1,2,3,4,5,101,102,103,103,104,105,106,107,108,109,109,204,204,297,297,390,390,483,484,578,580,674,675,770,771,864,864,957,1050,1144,1145]
def row57 : Array Nat := #[0,0,1,2,3,4,100,101,102,102,103,104,105,106,107,108,108,203,203,296,296,389,389,482,483,577,579,672,674,768,769,862,862,955,1049,1143,1144]
def row58 : Array Nat := #[0,1,2,3,4,5,6,7,101,102,103,104,105,106,107,107,200,200,293,293,386,386,479,480,482,484,578,579,674,766,860,861,955,1049,1143,1144]
def row59 : Array Nat := #[0,1,2,3,4,5,6,100,101,102,103,104,105,106,106,199,199,292,292,385,385,478,479,481,483,577,578,673,765,859,860,954,1048,1142,1143]
def row60 : Array Nat := #[0,1,2,3,4,5,99,100,101,102,103,104,105,105,198,198,291,291,384,384,477,478,480,482,576,577,672,764,858,859,953,1047,1048,1049]
def row61 : Array Nat := #[0,1,2,3,4,98,99,100,101,102,103,104,104,197,197,290,290,383,383,476,477,479,481,575,576,671,763,857,858,952,953,957,1035]
def row62 : Array Nat := #[0,1,2,3,97,98,99,100,101,102,103,103,196,196,289,289,382,382,475,476,478,480,573,575,669,762,763,857,858,862,955,1034]
def row63 : Array Nat := #[0,1,2,2,3,4,5,6,7,8,8,103,103,196,196,289,289,382,383,477,479,572,574,668,669,762,762,763,855,940,941]
def row64 : Array Nat := #[0,1,1,2,3,4,5,6,7,7,102,102,195,195,288,288,381,382,476,478,571,573,667,668,669,669,761,846,859,860]
def row65 : Array Nat := #[0,0,1,2,3,4,5,6,6,101,101,194,194,287,287,380,381,475,477,478,572,572,573,664,667,752,765,858,859]
def row66 : Array Nat := #[0,1,2,3,4,5,6,6,99,99,192,192,285,285,378,379,381,383,476,477,571,572,664,664,752,765,858,859]
def row67 : Array Nat := #[0,1,2,3,4,5,5,98,98,191,191,284,284,377,378,380,382,475,476,569,570,658,658,671,764,767,768]
def row68 : Array Nat := #[0,1,2,3,4,4,97,97,190,190,283,283,376,377,379,381,470,474,475,564,572,575,670,673,674,675]
def row69 : Array Nat := #[0,1,2,3,3,96,96,189,189,282,282,283,284,286,288,379,381,474,476,571,574,669,672,673,674]
def row70 : Array Nat := #[0,1,2,2,95,95,188,188,189,189,190,191,193,195,286,288,383,475,570,573,668,671,672,673]
def row71 : Array Nat := #[0,1,1,94,94,95,95,96,96,97,98,100,100,193,195,290,384,479,572,667,670,671,672]
def row72 : Array Nat := #[0,0,1,1,2,2,3,3,4,5,5,5,100,101,197,291,386,481,576,669,670,671]
def row73 : Array Nat := #[0,1,1,2,2,3,3,4,5,5,5,100,101,197,291,386,481,574,575,576,670]
def row74 : Array Nat := #[0,0,1,1,2,2,3,4,4,4,99,100,196,290,385,478,573,574,575,576]
def row75 : Array Nat := #[0,1,1,2,2,3,4,4,4,99,100,196,290,383,478,479,480,481,575]
def row76 : Array Nat := #[0,0,1,1,2,3,3,3,98,99,195,287,382,383,478,479,480,481]
def row77 : Array Nat := #[0,1,1,2,3,3,3,98,99,193,287,288,383,384,385,386,480]
def row78 : Array Nat := #[0,0,1,2,2,2,97,98,192,193,287,287,382,384,385,386]
def row79 : Array Nat := #[0,1,2,2,2,95,96,98,192,193,287,289,290,291,385]
def row80 : Array Nat := #[0,1,1,1,94,95,97,188,191,195,288,289,290,291]
def row81 : Array Nat := #[0,0,0,1,2,2,97,98,194,195,196,197,290]
def row82 : Array Nat := #[0,0,1,2,2,97,98,192,193,194,195,196]
def row83 : Array Nat := #[0,1,2,2,95,96,98,99,100,101,102]
def row84 : Array Nat := #[0,1,1,94,95,97,98,99,100,101]
def row85 : Array Nat := #[0,0,1,2,2,3,4,5,6]
def row86 : Array Nat := #[0,1,2,2,3,4,5,6]
def row87 : Array Nat := #[0,1,1,2,3,4,5]
def row88 : Array Nat := #[0,0,1,2,3,4]
def row89 : Array Nat := #[0,1,2,3,4]
def row90 : Array Nat := #[0,1,2,3]
def row91 : Array Nat := #[0,1,2]
def row92 : Array Nat := #[0,1]
def row93 : Array Nat := #[0]
def table := #[row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,row20,row21,row22,row23,row24,row25,row26,row27,row28,row29,row30,row31,row32,row33,row34,row35,row36,row37,row38,row39,row40,row41,row42,row43,row44,row45,row46,row47,row48,row49,row50,row51,row52,row53,row54,row55,row56,row57,row58,row59,row60,row61,row62,row63,row64,row65,row66,row67,row68,row69,row70,row71,row72,row73,row74,row75,row76,row77,row78,row79,row80,row81,row82,row83,row84,row85,row86,row87,row88,row89,row90,row91,row92,row93]
def value (i n : Nat) : Nat := ((table[i]?.getD #[])[n]?).getD 0
def word := span site 0 93
theorem target : Fold word (word.map Prod.snd) 33 0 := by
  exact (.pair _ _ rfl (.pair _ _ rfl (.pair _ _ rfl (.skip _ (.pair _ _ rfl (.pair _ _ rfl (.pair _ _ rfl (.pair _ _ rfl (.pair _ _ rfl (.pair _ _ rfl (.skip _ .empty) (.skip _ .empty)) (.skip _ .empty)) (.skip _ .empty)) (.pair _ _ rfl (.skip _ (.skip _ .empty)) (.pair _ _ rfl (.skip _ .empty) .empty))) (.skip _ .empty)) .empty)) .empty) .empty) (.pair _ _ rfl (.pair _ _ rfl (.pair _ _ rfl (.skip _ (.pair _ _ rfl (.pair _ _ rfl (.pair _ _ rfl (.pair _ _ rfl (.pair _ _ rfl (.pair _ _ rfl (.skip _ .empty) (.skip _ .empty)) (.skip _ .empty)) (.skip _ .empty)) (.pair _ _ rfl (.skip _ (.skip _ .empty)) (.pair _ _ rfl (.skip _ .empty) .empty))) (.skip _ .empty)) .empty)) .empty) .empty) (.pair _ _ rfl (.pair _ _ rfl (.pair _ _ rfl (.skip _ (.pair _ _ rfl (.pair _ _ rfl (.pair _ _ rfl (.pair _ _ rfl (.pair _ _ rfl (.pair _ _ rfl (.skip _ .empty) (.skip _ .empty)) (.skip _ .empty)) (.skip _ .empty)) (.pair _ _ rfl (.skip _ (.skip _ .empty)) (.pair _ _ rfl (.skip _ .empty) .empty))) (.skip _ .empty)) .empty)) .empty) .empty) .empty)))
private theorem checked0 : rowOK 93 94 site value 0 = true := by decide
private theorem checked1 : rowOK 93 94 site value 1 = true := by decide
private theorem checked2 : rowOK 93 94 site value 2 = true := by decide
private theorem checked3 : rowOK 93 94 site value 3 = true := by decide
private theorem checked4 : rowOK 93 94 site value 4 = true := by decide
private theorem checked5 : rowOK 93 94 site value 5 = true := by decide
private theorem checked6 : rowOK 93 94 site value 6 = true := by decide
private theorem checked7 : rowOK 93 94 site value 7 = true := by decide
private theorem checked8 : rowOK 93 94 site value 8 = true := by decide
private theorem checked9 : rowOK 93 94 site value 9 = true := by decide
private theorem checked10 : rowOK 93 94 site value 10 = true := by decide
private theorem checked11 : rowOK 93 94 site value 11 = true := by decide
private theorem checked12 : rowOK 93 94 site value 12 = true := by decide
private theorem checked13 : rowOK 93 94 site value 13 = true := by decide
private theorem checked14 : rowOK 93 94 site value 14 = true := by decide
private theorem checked15 : rowOK 93 94 site value 15 = true := by decide
private theorem checked16 : rowOK 93 94 site value 16 = true := by decide
private theorem checked17 : rowOK 93 94 site value 17 = true := by decide
private theorem checked18 : rowOK 93 94 site value 18 = true := by decide
private theorem checked19 : rowOK 93 94 site value 19 = true := by decide
private theorem checked20 : rowOK 93 94 site value 20 = true := by decide
private theorem checked21 : rowOK 93 94 site value 21 = true := by decide
private theorem checked22 : rowOK 93 94 site value 22 = true := by decide
private theorem checked23 : rowOK 93 94 site value 23 = true := by decide
private theorem checked24 : rowOK 93 94 site value 24 = true := by decide
private theorem checked25 : rowOK 93 94 site value 25 = true := by decide
private theorem checked26 : rowOK 93 94 site value 26 = true := by decide
private theorem checked27 : rowOK 93 94 site value 27 = true := by decide
private theorem checked28 : rowOK 93 94 site value 28 = true := by decide
private theorem checked29 : rowOK 93 94 site value 29 = true := by decide
private theorem checked30 : rowOK 93 94 site value 30 = true := by decide
private theorem checked31 : rowOK 93 94 site value 31 = true := by decide
private theorem checked32 : rowOK 93 94 site value 32 = true := by decide
private theorem checked33 : rowOK 93 94 site value 33 = true := by decide
private theorem checked34 : rowOK 93 94 site value 34 = true := by decide
private theorem checked35 : rowOK 93 94 site value 35 = true := by decide
private theorem checked36 : rowOK 93 94 site value 36 = true := by decide
private theorem checked37 : rowOK 93 94 site value 37 = true := by decide
private theorem checked38 : rowOK 93 94 site value 38 = true := by decide
private theorem checked39 : rowOK 93 94 site value 39 = true := by decide
private theorem checked40 : rowOK 93 94 site value 40 = true := by decide
private theorem checked41 : rowOK 93 94 site value 41 = true := by decide
private theorem checked42 : rowOK 93 94 site value 42 = true := by decide
private theorem checked43 : rowOK 93 94 site value 43 = true := by decide
private theorem checked44 : rowOK 93 94 site value 44 = true := by decide
private theorem checked45 : rowOK 93 94 site value 45 = true := by decide
private theorem checked46 : rowOK 93 94 site value 46 = true := by decide
private theorem checked47 : rowOK 93 94 site value 47 = true := by decide
private theorem checked48 : rowOK 93 94 site value 48 = true := by decide
private theorem checked49 : rowOK 93 94 site value 49 = true := by decide
private theorem checked50 : rowOK 93 94 site value 50 = true := by decide
private theorem checked51 : rowOK 93 94 site value 51 = true := by decide
private theorem checked52 : rowOK 93 94 site value 52 = true := by decide
private theorem checked53 : rowOK 93 94 site value 53 = true := by decide
private theorem checked54 : rowOK 93 94 site value 54 = true := by decide
private theorem checked55 : rowOK 93 94 site value 55 = true := by decide
private theorem checked56 : rowOK 93 94 site value 56 = true := by decide
private theorem checked57 : rowOK 93 94 site value 57 = true := by decide
private theorem checked58 : rowOK 93 94 site value 58 = true := by decide
private theorem checked59 : rowOK 93 94 site value 59 = true := by decide
private theorem checked60 : rowOK 93 94 site value 60 = true := by decide
private theorem checked61 : rowOK 93 94 site value 61 = true := by decide
private theorem checked62 : rowOK 93 94 site value 62 = true := by decide
private theorem checked63 : rowOK 93 94 site value 63 = true := by decide
private theorem checked64 : rowOK 93 94 site value 64 = true := by decide
private theorem checked65 : rowOK 93 94 site value 65 = true := by decide
private theorem checked66 : rowOK 93 94 site value 66 = true := by decide
private theorem checked67 : rowOK 93 94 site value 67 = true := by decide
private theorem checked68 : rowOK 93 94 site value 68 = true := by decide
private theorem checked69 : rowOK 93 94 site value 69 = true := by decide
private theorem checked70 : rowOK 93 94 site value 70 = true := by decide
private theorem checked71 : rowOK 93 94 site value 71 = true := by decide
private theorem checked72 : rowOK 93 94 site value 72 = true := by decide
private theorem checked73 : rowOK 93 94 site value 73 = true := by decide
private theorem checked74 : rowOK 93 94 site value 74 = true := by decide
private theorem checked75 : rowOK 93 94 site value 75 = true := by decide
private theorem checked76 : rowOK 93 94 site value 76 = true := by decide
private theorem checked77 : rowOK 93 94 site value 77 = true := by decide
private theorem checked78 : rowOK 93 94 site value 78 = true := by decide
private theorem checked79 : rowOK 93 94 site value 79 = true := by decide
private theorem checked80 : rowOK 93 94 site value 80 = true := by decide
private theorem checked81 : rowOK 93 94 site value 81 = true := by decide
private theorem checked82 : rowOK 93 94 site value 82 = true := by decide
private theorem checked83 : rowOK 93 94 site value 83 = true := by decide
private theorem checked84 : rowOK 93 94 site value 84 = true := by decide
private theorem checked85 : rowOK 93 94 site value 85 = true := by decide
private theorem checked86 : rowOK 93 94 site value 86 = true := by decide
private theorem checked87 : rowOK 93 94 site value 87 = true := by decide
private theorem checked88 : rowOK 93 94 site value 88 = true := by decide
private theorem checked89 : rowOK 93 94 site value 89 = true := by decide
private theorem checked90 : rowOK 93 94 site value 90 = true := by decide
private theorem checked91 : rowOK 93 94 site value 91 = true := by decide
private theorem checked92 : rowOK 93 94 site value 92 = true := by decide
theorem checked (i : Nat) (hi : i < 93) : rowOK 93 94 site value i = true := by
  by_cases bound46 : i < 46
  ·
    by_cases bound23 : i < 23
    ·
      by_cases bound11 : i < 11
      ·
        by_cases bound5 : i < 5
        ·
          by_cases bound2 : i < 2
          ·
            by_cases bound1 : i < 1
            ·
              exact (show i = 0 by omega) ▸ checked0
            ·
              exact (show i = 1 by omega) ▸ checked1
          ·
            by_cases bound3 : i < 3
            ·
              exact (show i = 2 by omega) ▸ checked2
            ·
              by_cases bound4 : i < 4
              ·
                exact (show i = 3 by omega) ▸ checked3
              ·
                exact (show i = 4 by omega) ▸ checked4
        ·
          by_cases bound8 : i < 8
          ·
            by_cases bound6 : i < 6
            ·
              exact (show i = 5 by omega) ▸ checked5
            ·
              by_cases bound7 : i < 7
              ·
                exact (show i = 6 by omega) ▸ checked6
              ·
                exact (show i = 7 by omega) ▸ checked7
          ·
            by_cases bound9 : i < 9
            ·
              exact (show i = 8 by omega) ▸ checked8
            ·
              by_cases bound10 : i < 10
              ·
                exact (show i = 9 by omega) ▸ checked9
              ·
                exact (show i = 10 by omega) ▸ checked10
      ·
        by_cases bound17 : i < 17
        ·
          by_cases bound14 : i < 14
          ·
            by_cases bound12 : i < 12
            ·
              exact (show i = 11 by omega) ▸ checked11
            ·
              by_cases bound13 : i < 13
              ·
                exact (show i = 12 by omega) ▸ checked12
              ·
                exact (show i = 13 by omega) ▸ checked13
          ·
            by_cases bound15 : i < 15
            ·
              exact (show i = 14 by omega) ▸ checked14
            ·
              by_cases bound16 : i < 16
              ·
                exact (show i = 15 by omega) ▸ checked15
              ·
                exact (show i = 16 by omega) ▸ checked16
        ·
          by_cases bound20 : i < 20
          ·
            by_cases bound18 : i < 18
            ·
              exact (show i = 17 by omega) ▸ checked17
            ·
              by_cases bound19 : i < 19
              ·
                exact (show i = 18 by omega) ▸ checked18
              ·
                exact (show i = 19 by omega) ▸ checked19
          ·
            by_cases bound21 : i < 21
            ·
              exact (show i = 20 by omega) ▸ checked20
            ·
              by_cases bound22 : i < 22
              ·
                exact (show i = 21 by omega) ▸ checked21
              ·
                exact (show i = 22 by omega) ▸ checked22
    ·
      by_cases bound34 : i < 34
      ·
        by_cases bound28 : i < 28
        ·
          by_cases bound25 : i < 25
          ·
            by_cases bound24 : i < 24
            ·
              exact (show i = 23 by omega) ▸ checked23
            ·
              exact (show i = 24 by omega) ▸ checked24
          ·
            by_cases bound26 : i < 26
            ·
              exact (show i = 25 by omega) ▸ checked25
            ·
              by_cases bound27 : i < 27
              ·
                exact (show i = 26 by omega) ▸ checked26
              ·
                exact (show i = 27 by omega) ▸ checked27
        ·
          by_cases bound31 : i < 31
          ·
            by_cases bound29 : i < 29
            ·
              exact (show i = 28 by omega) ▸ checked28
            ·
              by_cases bound30 : i < 30
              ·
                exact (show i = 29 by omega) ▸ checked29
              ·
                exact (show i = 30 by omega) ▸ checked30
          ·
            by_cases bound32 : i < 32
            ·
              exact (show i = 31 by omega) ▸ checked31
            ·
              by_cases bound33 : i < 33
              ·
                exact (show i = 32 by omega) ▸ checked32
              ·
                exact (show i = 33 by omega) ▸ checked33
      ·
        by_cases bound40 : i < 40
        ·
          by_cases bound37 : i < 37
          ·
            by_cases bound35 : i < 35
            ·
              exact (show i = 34 by omega) ▸ checked34
            ·
              by_cases bound36 : i < 36
              ·
                exact (show i = 35 by omega) ▸ checked35
              ·
                exact (show i = 36 by omega) ▸ checked36
          ·
            by_cases bound38 : i < 38
            ·
              exact (show i = 37 by omega) ▸ checked37
            ·
              by_cases bound39 : i < 39
              ·
                exact (show i = 38 by omega) ▸ checked38
              ·
                exact (show i = 39 by omega) ▸ checked39
        ·
          by_cases bound43 : i < 43
          ·
            by_cases bound41 : i < 41
            ·
              exact (show i = 40 by omega) ▸ checked40
            ·
              by_cases bound42 : i < 42
              ·
                exact (show i = 41 by omega) ▸ checked41
              ·
                exact (show i = 42 by omega) ▸ checked42
          ·
            by_cases bound44 : i < 44
            ·
              exact (show i = 43 by omega) ▸ checked43
            ·
              by_cases bound45 : i < 45
              ·
                exact (show i = 44 by omega) ▸ checked44
              ·
                exact (show i = 45 by omega) ▸ checked45
  ·
    by_cases bound69 : i < 69
    ·
      by_cases bound57 : i < 57
      ·
        by_cases bound51 : i < 51
        ·
          by_cases bound48 : i < 48
          ·
            by_cases bound47 : i < 47
            ·
              exact (show i = 46 by omega) ▸ checked46
            ·
              exact (show i = 47 by omega) ▸ checked47
          ·
            by_cases bound49 : i < 49
            ·
              exact (show i = 48 by omega) ▸ checked48
            ·
              by_cases bound50 : i < 50
              ·
                exact (show i = 49 by omega) ▸ checked49
              ·
                exact (show i = 50 by omega) ▸ checked50
        ·
          by_cases bound54 : i < 54
          ·
            by_cases bound52 : i < 52
            ·
              exact (show i = 51 by omega) ▸ checked51
            ·
              by_cases bound53 : i < 53
              ·
                exact (show i = 52 by omega) ▸ checked52
              ·
                exact (show i = 53 by omega) ▸ checked53
          ·
            by_cases bound55 : i < 55
            ·
              exact (show i = 54 by omega) ▸ checked54
            ·
              by_cases bound56 : i < 56
              ·
                exact (show i = 55 by omega) ▸ checked55
              ·
                exact (show i = 56 by omega) ▸ checked56
      ·
        by_cases bound63 : i < 63
        ·
          by_cases bound60 : i < 60
          ·
            by_cases bound58 : i < 58
            ·
              exact (show i = 57 by omega) ▸ checked57
            ·
              by_cases bound59 : i < 59
              ·
                exact (show i = 58 by omega) ▸ checked58
              ·
                exact (show i = 59 by omega) ▸ checked59
          ·
            by_cases bound61 : i < 61
            ·
              exact (show i = 60 by omega) ▸ checked60
            ·
              by_cases bound62 : i < 62
              ·
                exact (show i = 61 by omega) ▸ checked61
              ·
                exact (show i = 62 by omega) ▸ checked62
        ·
          by_cases bound66 : i < 66
          ·
            by_cases bound64 : i < 64
            ·
              exact (show i = 63 by omega) ▸ checked63
            ·
              by_cases bound65 : i < 65
              ·
                exact (show i = 64 by omega) ▸ checked64
              ·
                exact (show i = 65 by omega) ▸ checked65
          ·
            by_cases bound67 : i < 67
            ·
              exact (show i = 66 by omega) ▸ checked66
            ·
              by_cases bound68 : i < 68
              ·
                exact (show i = 67 by omega) ▸ checked67
              ·
                exact (show i = 68 by omega) ▸ checked68
    ·
      by_cases bound81 : i < 81
      ·
        by_cases bound75 : i < 75
        ·
          by_cases bound72 : i < 72
          ·
            by_cases bound70 : i < 70
            ·
              exact (show i = 69 by omega) ▸ checked69
            ·
              by_cases bound71 : i < 71
              ·
                exact (show i = 70 by omega) ▸ checked70
              ·
                exact (show i = 71 by omega) ▸ checked71
          ·
            by_cases bound73 : i < 73
            ·
              exact (show i = 72 by omega) ▸ checked72
            ·
              by_cases bound74 : i < 74
              ·
                exact (show i = 73 by omega) ▸ checked73
              ·
                exact (show i = 74 by omega) ▸ checked74
        ·
          by_cases bound78 : i < 78
          ·
            by_cases bound76 : i < 76
            ·
              exact (show i = 75 by omega) ▸ checked75
            ·
              by_cases bound77 : i < 77
              ·
                exact (show i = 76 by omega) ▸ checked76
              ·
                exact (show i = 77 by omega) ▸ checked77
          ·
            by_cases bound79 : i < 79
            ·
              exact (show i = 78 by omega) ▸ checked78
            ·
              by_cases bound80 : i < 80
              ·
                exact (show i = 79 by omega) ▸ checked79
              ·
                exact (show i = 80 by omega) ▸ checked80
      ·
        by_cases bound87 : i < 87
        ·
          by_cases bound84 : i < 84
          ·
            by_cases bound82 : i < 82
            ·
              exact (show i = 81 by omega) ▸ checked81
            ·
              by_cases bound83 : i < 83
              ·
                exact (show i = 82 by omega) ▸ checked82
              ·
                exact (show i = 83 by omega) ▸ checked83
          ·
            by_cases bound85 : i < 85
            ·
              exact (show i = 84 by omega) ▸ checked84
            ·
              by_cases bound86 : i < 86
              ·
                exact (show i = 85 by omega) ▸ checked85
              ·
                exact (show i = 86 by omega) ▸ checked86
        ·
          by_cases bound90 : i < 90
          ·
            by_cases bound88 : i < 88
            ·
              exact (show i = 87 by omega) ▸ checked87
            ·
              by_cases bound89 : i < 89
              ·
                exact (show i = 88 by omega) ▸ checked88
              ·
                exact (show i = 89 by omega) ▸ checked89
          ·
            by_cases bound91 : i < 91
            ·
              exact (show i = 90 by omega) ▸ checked90
            ·
              by_cases bound92 : i < 92
              ·
                exact (show i = 91 by omega) ▸ checked91
              ·
                exact (show i = 92 by omega) ▸ checked92
/-- Every distinct compatible rival has at most 32 pairs. -/
theorem witness_unique : Fold word (word.map Prod.snd) 33 0 ∧
    ∀ ts k d, Fold word ts k d → ts ≠ word.map Prod.snd → k < 33 := by
  refine ⟨target, ?_⟩
  intro ts k d rival diff
  have h := bound checked rival 0 93 (by decide) rfl
  have top : value 0 93 = 33*94 := by decide
  rw [top] at h
  have hd : d ≠ 0 := fun e => diff (trace_of_zero rival e)
  omega
end RNA.Witness93
#print axioms RNA.Witness93.witness_unique
