# Certificate coverage

The file [data/rows.json](data/rows.json) has SHA-256 prefix <!-- const:rows_json_sha256_short -->2b8451942ee35782<!-- /const -->. Each row gives a set of moduli with fewer possible positions than moduli. The positions in the last column were counted by the Python verifier. Lean proves the bounds in the preceding column.

| Result | Base range needed | Coverage through | Rows | Moduli per row | Upper bound on positions | Largest observed union |
|---|---|---:|---:|---:|---:|---:|
| T2 | <!-- const:tier4_N0 -->26500<!-- /const -->–<!-- const:tier4_target_hi -->52999<!-- /const --> | <!-- const:tier4_cover_hi -->58146<!-- /const --> | <!-- const:tier4_rows -->18<!-- /const --> | <!-- const:tier4_S -->1567<!-- /const --> | <!-- const:tier4_H_bound -->1566<!-- /const --> | <!-- const:tier4_H_actual_max -->1511<!-- /const --> |
| T3 | <!-- const:tier17_4_N0 -->49000<!-- /const -->–<!-- const:tier17_4_target_hi -->97999<!-- /const --> | <!-- const:tier17_4_cover_hi -->100569<!-- /const --> | <!-- const:tier17_4_rows -->18<!-- /const --> | <!-- const:tier17_4_S -->1911<!-- /const --> | <!-- const:tier17_4_H_bound -->1910<!-- /const --> | <!-- const:tier17_4_H_actual_max -->1813<!-- /const --> |
| T4 | <!-- const:tier9_2_N0 -->74000<!-- /const -->–<!-- const:tier9_2_target_hi -->147999<!-- /const --> | <!-- const:tier9_2_cover_hi -->153129<!-- /const --> | <!-- const:tier9_2_rows -->27<!-- /const --> | <!-- const:tier9_2_S -->1911<!-- /const --> | <!-- const:tier9_2_H_bound -->1910<!-- /const --> | <!-- const:tier9_2_H_actual_max -->1838<!-- /const --> |
