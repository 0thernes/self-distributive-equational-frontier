module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import SelfDistributive.Equations
public import SelfDistributive.AtomicEdges.Shard0
public import SelfDistributive.AtomicEdges.Shard1
public import SelfDistributive.AtomicEdges.Shard2
public import SelfDistributive.AtomicEdges.Shard3

/-!
# Exact Collapse of All 410 Chiral Equations onto 104 Finite Classes (`SelfDistributive.ClassEquiv`)

Proves `FinImplies Eq_m Eq_{rep(m)} ∧ FinImplies Eq_{rep(m)} Eq_m` for every
equation `m ∈ Fin 410`, collapsing the `410 × 410 = 168,100`-pair finite-shelf
matrix cleanly onto the `104 × 104 = 10,816`-pair quotient poset.
-/

namespace SelfDistributive.ClassEquiv

open SelfDistributive SelfDistributive.Equations SelfDistributive.AtomicEdges

@[expose] public section

/-- Canonical finite equivalence class index (`0..103`) for each equation `0..409`. -/
def classOf (i : Fin 410) : Fin 104 :=
  if i.val < 205 then
    if i.val < 102 then
      if i.val < 51 then
        if i.val < 25 then
          if i.val < 12 then
            if i.val < 6 then
              if i.val < 3 then
                if i.val < 1 then
                  ⟨0, by decide⟩
                else
                  if i.val < 2 then
                    ⟨1, by decide⟩
                  else
                    ⟨2, by decide⟩
              else
                if i.val < 4 then
                  ⟨3, by decide⟩
                else
                  if i.val < 5 then
                    ⟨4, by decide⟩
                  else
                    ⟨1, by decide⟩
            else
              if i.val < 9 then
                if i.val < 7 then
                  ⟨1, by decide⟩
                else
                  if i.val < 8 then
                    ⟨5, by decide⟩
                  else
                    ⟨6, by decide⟩
              else
                if i.val < 10 then
                  ⟨7, by decide⟩
                else
                  if i.val < 11 then
                    ⟨3, by decide⟩
                  else
                    ⟨3, by decide⟩
          else
            if i.val < 18 then
              if i.val < 15 then
                if i.val < 13 then
                  ⟨8, by decide⟩
                else
                  if i.val < 14 then
                    ⟨9, by decide⟩
                  else
                    ⟨1, by decide⟩
              else
                if i.val < 16 then
                  ⟨10, by decide⟩
                else
                  if i.val < 17 then
                    ⟨1, by decide⟩
                  else
                    ⟨1, by decide⟩
            else
              if i.val < 21 then
                if i.val < 19 then
                  ⟨8, by decide⟩
                else
                  if i.val < 20 then
                    ⟨1, by decide⟩
                  else
                    ⟨1, by decide⟩
              else
                if i.val < 23 then
                  if i.val < 22 then
                    ⟨1, by decide⟩
                  else
                    ⟨11, by decide⟩
                else
                  if i.val < 24 then
                    ⟨3, by decide⟩
                  else
                    ⟨12, by decide⟩
        else
          if i.val < 38 then
            if i.val < 31 then
              if i.val < 28 then
                if i.val < 26 then
                  ⟨13, by decide⟩
                else
                  if i.val < 27 then
                    ⟨3, by decide⟩
                  else
                    ⟨14, by decide⟩
              else
                if i.val < 29 then
                  ⟨9, by decide⟩
                else
                  if i.val < 30 then
                    ⟨1, by decide⟩
                  else
                    ⟨15, by decide⟩
            else
              if i.val < 34 then
                if i.val < 32 then
                  ⟨1, by decide⟩
                else
                  if i.val < 33 then
                    ⟨1, by decide⟩
                  else
                    ⟨4, by decide⟩
              else
                if i.val < 36 then
                  if i.val < 35 then
                    ⟨1, by decide⟩
                  else
                    ⟨1, by decide⟩
                else
                  if i.val < 37 then
                    ⟨1, by decide⟩
                  else
                    ⟨16, by decide⟩
          else
            if i.val < 44 then
              if i.val < 41 then
                if i.val < 39 then
                  ⟨17, by decide⟩
                else
                  if i.val < 40 then
                    ⟨18, by decide⟩
                  else
                    ⟨19, by decide⟩
              else
                if i.val < 42 then
                  ⟨16, by decide⟩
                else
                  if i.val < 43 then
                    ⟨20, by decide⟩
                  else
                    ⟨19, by decide⟩
            else
              if i.val < 47 then
                if i.val < 45 then
                  ⟨17, by decide⟩
                else
                  if i.val < 46 then
                    ⟨19, by decide⟩
                  else
                    ⟨21, by decide⟩
              else
                if i.val < 49 then
                  if i.val < 48 then
                    ⟨22, by decide⟩
                  else
                    ⟨23, by decide⟩
                else
                  if i.val < 50 then
                    ⟨6, by decide⟩
                  else
                    ⟨6, by decide⟩
      else
        if i.val < 76 then
          if i.val < 63 then
            if i.val < 57 then
              if i.val < 54 then
                if i.val < 52 then
                  ⟨24, by decide⟩
                else
                  if i.val < 53 then
                    ⟨25, by decide⟩
                  else
                    ⟨3, by decide⟩
              else
                if i.val < 55 then
                  ⟨26, by decide⟩
                else
                  if i.val < 56 then
                    ⟨3, by decide⟩
                  else
                    ⟨3, by decide⟩
            else
              if i.val < 60 then
                if i.val < 58 then
                  ⟨24, by decide⟩
                else
                  if i.val < 59 then
                    ⟨3, by decide⟩
                  else
                    ⟨3, by decide⟩
              else
                if i.val < 61 then
                  ⟨3, by decide⟩
                else
                  if i.val < 62 then
                    ⟨27, by decide⟩
                  else
                    ⟨28, by decide⟩
          else
            if i.val < 69 then
              if i.val < 66 then
                if i.val < 64 then
                  ⟨1, by decide⟩
                else
                  if i.val < 65 then
                    ⟨29, by decide⟩
                  else
                    ⟨9, by decide⟩
              else
                if i.val < 67 then
                  ⟨1, by decide⟩
                else
                  if i.val < 68 then
                    ⟨27, by decide⟩
                  else
                    ⟨1, by decide⟩
            else
              if i.val < 72 then
                if i.val < 70 then
                  ⟨1, by decide⟩
                else
                  if i.val < 71 then
                    ⟨1, by decide⟩
                  else
                    ⟨30, by decide⟩
              else
                if i.val < 74 then
                  if i.val < 73 then
                    ⟨31, by decide⟩
                  else
                    ⟨1, by decide⟩
                else
                  if i.val < 75 then
                    ⟨32, by decide⟩
                  else
                    ⟨1, by decide⟩
        else
          if i.val < 89 then
            if i.val < 82 then
              if i.val < 79 then
                if i.val < 77 then
                  ⟨1, by decide⟩
                else
                  if i.val < 78 then
                    ⟨27, by decide⟩
                  else
                    ⟨1, by decide⟩
              else
                if i.val < 80 then
                  ⟨1, by decide⟩
                else
                  if i.val < 81 then
                    ⟨1, by decide⟩
                  else
                    ⟨27, by decide⟩
            else
              if i.val < 85 then
                if i.val < 83 then
                  ⟨1, by decide⟩
                else
                  if i.val < 84 then
                    ⟨1, by decide⟩
                  else
                    ⟨1, by decide⟩
              else
                if i.val < 87 then
                  if i.val < 86 then
                    ⟨27, by decide⟩
                  else
                    ⟨1, by decide⟩
                else
                  if i.val < 88 then
                    ⟨1, by decide⟩
                  else
                    ⟨1, by decide⟩
          else
            if i.val < 95 then
              if i.val < 92 then
                if i.val < 90 then
                  ⟨27, by decide⟩
                else
                  if i.val < 91 then
                    ⟨1, by decide⟩
                  else
                    ⟨1, by decide⟩
              else
                if i.val < 93 then
                  ⟨1, by decide⟩
                else
                  if i.val < 94 then
                    ⟨27, by decide⟩
                  else
                    ⟨1, by decide⟩
            else
              if i.val < 98 then
                if i.val < 96 then
                  ⟨1, by decide⟩
                else
                  if i.val < 97 then
                    ⟨1, by decide⟩
                  else
                    ⟨1, by decide⟩
              else
                if i.val < 100 then
                  if i.val < 99 then
                    ⟨5, by decide⟩
                  else
                    ⟨6, by decide⟩
                else
                  if i.val < 101 then
                    ⟨33, by decide⟩
                  else
                    ⟨34, by decide⟩
    else
      if i.val < 153 then
        if i.val < 127 then
          if i.val < 114 then
            if i.val < 108 then
              if i.val < 105 then
                if i.val < 103 then
                  ⟨6, by decide⟩
                else
                  if i.val < 104 then
                    ⟨35, by decide⟩
                  else
                    ⟨25, by decide⟩
              else
                if i.val < 106 then
                  ⟨3, by decide⟩
                else
                  if i.val < 107 then
                    ⟨7, by decide⟩
                  else
                    ⟨3, by decide⟩
            else
              if i.val < 111 then
                if i.val < 109 then
                  ⟨3, by decide⟩
                else
                  if i.val < 110 then
                    ⟨7, by decide⟩
                  else
                    ⟨3, by decide⟩
              else
                if i.val < 112 then
                  ⟨3, by decide⟩
                else
                  if i.val < 113 then
                    ⟨3, by decide⟩
                  else
                    ⟨8, by decide⟩
          else
            if i.val < 120 then
              if i.val < 117 then
                if i.val < 115 then
                  ⟨9, by decide⟩
                else
                  if i.val < 116 then
                    ⟨1, by decide⟩
                  else
                    ⟨36, by decide⟩
              else
                if i.val < 118 then
                  ⟨37, by decide⟩
                else
                  if i.val < 119 then
                    ⟨1, by decide⟩
                  else
                    ⟨8, by decide⟩
            else
              if i.val < 123 then
                if i.val < 121 then
                  ⟨1, by decide⟩
                else
                  if i.val < 122 then
                    ⟨1, by decide⟩
                  else
                    ⟨1, by decide⟩
              else
                if i.val < 125 then
                  if i.val < 124 then
                    ⟨38, by decide⟩
                  else
                    ⟨31, by decide⟩
                else
                  if i.val < 126 then
                    ⟨1, by decide⟩
                  else
                    ⟨10, by decide⟩
        else
          if i.val < 140 then
            if i.val < 133 then
              if i.val < 130 then
                if i.val < 128 then
                  ⟨1, by decide⟩
                else
                  if i.val < 129 then
                    ⟨1, by decide⟩
                  else
                    ⟨8, by decide⟩
              else
                if i.val < 131 then
                  ⟨1, by decide⟩
                else
                  if i.val < 132 then
                    ⟨1, by decide⟩
                  else
                    ⟨1, by decide⟩
            else
              if i.val < 136 then
                if i.val < 134 then
                  ⟨8, by decide⟩
                else
                  if i.val < 135 then
                    ⟨1, by decide⟩
                  else
                    ⟨1, by decide⟩
              else
                if i.val < 138 then
                  if i.val < 137 then
                    ⟨1, by decide⟩
                  else
                    ⟨39, by decide⟩
                else
                  if i.val < 139 then
                    ⟨1, by decide⟩
                  else
                    ⟨1, by decide⟩
          else
            if i.val < 146 then
              if i.val < 143 then
                if i.val < 141 then
                  ⟨1, by decide⟩
                else
                  if i.val < 142 then
                    ⟨8, by decide⟩
                  else
                    ⟨1, by decide⟩
              else
                if i.val < 144 then
                  ⟨1, by decide⟩
                else
                  if i.val < 145 then
                    ⟨1, by decide⟩
                  else
                    ⟨8, by decide⟩
            else
              if i.val < 149 then
                if i.val < 147 then
                  ⟨1, by decide⟩
                else
                  if i.val < 148 then
                    ⟨1, by decide⟩
                  else
                    ⟨1, by decide⟩
              else
                if i.val < 151 then
                  if i.val < 150 then
                    ⟨1, by decide⟩
                  else
                    ⟨5, by decide⟩
                else
                  if i.val < 152 then
                    ⟨6, by decide⟩
                  else
                    ⟨7, by decide⟩
      else
        if i.val < 179 then
          if i.val < 166 then
            if i.val < 159 then
              if i.val < 156 then
                if i.val < 154 then
                  ⟨3, by decide⟩
                else
                  if i.val < 155 then
                    ⟨3, by decide⟩
                  else
                    ⟨7, by decide⟩
              else
                if i.val < 157 then
                  ⟨3, by decide⟩
                else
                  if i.val < 158 then
                    ⟨3, by decide⟩
                  else
                    ⟨40, by decide⟩
            else
              if i.val < 162 then
                if i.val < 160 then
                  ⟨13, by decide⟩
                else
                  if i.val < 161 then
                    ⟨41, by decide⟩
                  else
                    ⟨42, by decide⟩
              else
                if i.val < 164 then
                  if i.val < 163 then
                    ⟨3, by decide⟩
                  else
                    ⟨3, by decide⟩
                else
                  if i.val < 165 then
                    ⟨3, by decide⟩
                  else
                    ⟨43, by decide⟩
          else
            if i.val < 172 then
              if i.val < 169 then
                if i.val < 167 then
                  ⟨44, by decide⟩
                else
                  if i.val < 168 then
                    ⟨1, by decide⟩
                  else
                    ⟨8, by decide⟩
              else
                if i.val < 170 then
                  ⟨9, by decide⟩
                else
                  if i.val < 171 then
                    ⟨1, by decide⟩
                  else
                    ⟨8, by decide⟩
            else
              if i.val < 175 then
                if i.val < 173 then
                  ⟨1, by decide⟩
                else
                  if i.val < 174 then
                    ⟨1, by decide⟩
                  else
                    ⟨1, by decide⟩
              else
                if i.val < 177 then
                  if i.val < 176 then
                    ⟨8, by decide⟩
                  else
                    ⟨9, by decide⟩
                else
                  if i.val < 178 then
                    ⟨1, by decide⟩
                  else
                    ⟨10, by decide⟩
        else
          if i.val < 192 then
            if i.val < 185 then
              if i.val < 182 then
                if i.val < 180 then
                  ⟨1, by decide⟩
                else
                  if i.val < 181 then
                    ⟨1, by decide⟩
                  else
                    ⟨8, by decide⟩
              else
                if i.val < 183 then
                  ⟨1, by decide⟩
                else
                  if i.val < 184 then
                    ⟨1, by decide⟩
                  else
                    ⟨1, by decide⟩
            else
              if i.val < 188 then
                if i.val < 186 then
                  ⟨8, by decide⟩
                else
                  if i.val < 187 then
                    ⟨1, by decide⟩
                  else
                    ⟨1, by decide⟩
              else
                if i.val < 190 then
                  if i.val < 189 then
                    ⟨1, by decide⟩
                  else
                    ⟨8, by decide⟩
                else
                  if i.val < 191 then
                    ⟨1, by decide⟩
                  else
                    ⟨1, by decide⟩
          else
            if i.val < 198 then
              if i.val < 195 then
                if i.val < 193 then
                  ⟨1, by decide⟩
                else
                  if i.val < 194 then
                    ⟨39, by decide⟩
                  else
                    ⟨1, by decide⟩
              else
                if i.val < 196 then
                  ⟨1, by decide⟩
                else
                  if i.val < 197 then
                    ⟨1, by decide⟩
                  else
                    ⟨8, by decide⟩
            else
              if i.val < 201 then
                if i.val < 199 then
                  ⟨1, by decide⟩
                else
                  if i.val < 200 then
                    ⟨1, by decide⟩
                  else
                    ⟨1, by decide⟩
              else
                if i.val < 203 then
                  if i.val < 202 then
                    ⟨1, by decide⟩
                  else
                    ⟨45, by decide⟩
                else
                  if i.val < 204 then
                    ⟨3, by decide⟩
                  else
                    ⟨46, by decide⟩
  else
    if i.val < 307 then
      if i.val < 256 then
        if i.val < 230 then
          if i.val < 217 then
            if i.val < 211 then
              if i.val < 208 then
                if i.val < 206 then
                  ⟨47, by decide⟩
                else
                  if i.val < 207 then
                    ⟨3, by decide⟩
                  else
                    ⟨48, by decide⟩
              else
                if i.val < 209 then
                  ⟨49, by decide⟩
                else
                  if i.val < 210 then
                    ⟨3, by decide⟩
                  else
                    ⟨50, by decide⟩
            else
              if i.val < 214 then
                if i.val < 212 then
                  ⟨13, by decide⟩
                else
                  if i.val < 213 then
                    ⟨3, by decide⟩
                  else
                    ⟨12, by decide⟩
              else
                if i.val < 215 then
                  ⟨41, by decide⟩
                else
                  if i.val < 216 then
                    ⟨3, by decide⟩
                  else
                    ⟨3, by decide⟩
          else
            if i.val < 223 then
              if i.val < 220 then
                if i.val < 218 then
                  ⟨51, by decide⟩
                else
                  if i.val < 219 then
                    ⟨9, by decide⟩
                  else
                    ⟨1, by decide⟩
              else
                if i.val < 221 then
                  ⟨52, by decide⟩
                else
                  if i.val < 222 then
                    ⟨37, by decide⟩
                  else
                    ⟨1, by decide⟩
            else
              if i.val < 226 then
                if i.val < 224 then
                  ⟨53, by decide⟩
                else
                  if i.val < 225 then
                    ⟨1, by decide⟩
                  else
                    ⟨1, by decide⟩
              else
                if i.val < 228 then
                  if i.val < 227 then
                    ⟨1, by decide⟩
                  else
                    ⟨54, by decide⟩
                else
                  if i.val < 229 then
                    ⟨31, by decide⟩
                  else
                    ⟨1, by decide⟩
        else
          if i.val < 243 then
            if i.val < 236 then
              if i.val < 233 then
                if i.val < 231 then
                  ⟨55, by decide⟩
                else
                  if i.val < 232 then
                    ⟨1, by decide⟩
                  else
                    ⟨1, by decide⟩
              else
                if i.val < 234 then
                  ⟨4, by decide⟩
                else
                  if i.val < 235 then
                    ⟨1, by decide⟩
                  else
                    ⟨1, by decide⟩
            else
              if i.val < 239 then
                if i.val < 237 then
                  ⟨1, by decide⟩
                else
                  if i.val < 238 then
                    ⟨56, by decide⟩
                  else
                    ⟨1, by decide⟩
              else
                if i.val < 241 then
                  if i.val < 240 then
                    ⟨1, by decide⟩
                  else
                    ⟨1, by decide⟩
                else
                  if i.val < 242 then
                    ⟨15, by decide⟩
                  else
                    ⟨1, by decide⟩
          else
            if i.val < 249 then
              if i.val < 246 then
                if i.val < 244 then
                  ⟨1, by decide⟩
                else
                  if i.val < 245 then
                    ⟨1, by decide⟩
                  else
                    ⟨15, by decide⟩
              else
                if i.val < 247 then
                  ⟨1, by decide⟩
                else
                  if i.val < 248 then
                    ⟨1, by decide⟩
                  else
                    ⟨1, by decide⟩
            else
              if i.val < 252 then
                if i.val < 250 then
                  ⟨4, by decide⟩
                else
                  if i.val < 251 then
                    ⟨1, by decide⟩
                  else
                    ⟨1, by decide⟩
              else
                if i.val < 254 then
                  if i.val < 253 then
                    ⟨1, by decide⟩
                  else
                    ⟨1, by decide⟩
                else
                  if i.val < 255 then
                    ⟨2, by decide⟩
                  else
                    ⟨3, by decide⟩
      else
        if i.val < 281 then
          if i.val < 268 then
            if i.val < 262 then
              if i.val < 259 then
                if i.val < 257 then
                  ⟨57, by decide⟩
                else
                  if i.val < 258 then
                    ⟨13, by decide⟩
                  else
                    ⟨3, by decide⟩
              else
                if i.val < 260 then
                  ⟨58, by decide⟩
                else
                  if i.val < 261 then
                    ⟨49, by decide⟩
                  else
                    ⟨3, by decide⟩
            else
              if i.val < 265 then
                if i.val < 263 then
                  ⟨59, by decide⟩
                else
                  if i.val < 264 then
                    ⟨60, by decide⟩
                  else
                    ⟨3, by decide⟩
              else
                if i.val < 266 then
                  ⟨61, by decide⟩
                else
                  if i.val < 267 then
                    ⟨3, by decide⟩
                  else
                    ⟨3, by decide⟩
          else
            if i.val < 274 then
              if i.val < 271 then
                if i.val < 269 then
                  ⟨3, by decide⟩
                else
                  if i.val < 270 then
                    ⟨62, by decide⟩
                  else
                    ⟨63, by decide⟩
              else
                if i.val < 272 then
                  ⟨1, by decide⟩
                else
                  if i.val < 273 then
                    ⟨64, by decide⟩
                  else
                    ⟨37, by decide⟩
            else
              if i.val < 277 then
                if i.val < 275 then
                  ⟨1, by decide⟩
                else
                  if i.val < 276 then
                    ⟨4, by decide⟩
                  else
                    ⟨1, by decide⟩
              else
                if i.val < 279 then
                  if i.val < 278 then
                    ⟨1, by decide⟩
                  else
                    ⟨1, by decide⟩
                else
                  if i.val < 280 then
                    ⟨14, by decide⟩
                  else
                    ⟨9, by decide⟩
        else
          if i.val < 294 then
            if i.val < 287 then
              if i.val < 284 then
                if i.val < 282 then
                  ⟨1, by decide⟩
                else
                  if i.val < 283 then
                    ⟨4, by decide⟩
                  else
                    ⟨1, by decide⟩
              else
                if i.val < 285 then
                  ⟨1, by decide⟩
                else
                  if i.val < 286 then
                    ⟨4, by decide⟩
                  else
                    ⟨1, by decide⟩
            else
              if i.val < 290 then
                if i.val < 288 then
                  ⟨1, by decide⟩
                else
                  if i.val < 289 then
                    ⟨1, by decide⟩
                  else
                    ⟨14, by decide⟩
              else
                if i.val < 292 then
                  if i.val < 291 then
                    ⟨1, by decide⟩
                  else
                    ⟨1, by decide⟩
                else
                  if i.val < 293 then
                    ⟨1, by decide⟩
                  else
                    ⟨4, by decide⟩
          else
            if i.val < 300 then
              if i.val < 297 then
                if i.val < 295 then
                  ⟨1, by decide⟩
                else
                  if i.val < 296 then
                    ⟨1, by decide⟩
                  else
                    ⟨1, by decide⟩
              else
                if i.val < 298 then
                  ⟨4, by decide⟩
                else
                  if i.val < 299 then
                    ⟨1, by decide⟩
                  else
                    ⟨1, by decide⟩
            else
              if i.val < 303 then
                if i.val < 301 then
                  ⟨1, by decide⟩
                else
                  if i.val < 302 then
                    ⟨4, by decide⟩
                  else
                    ⟨1, by decide⟩
              else
                if i.val < 305 then
                  if i.val < 304 then
                    ⟨1, by decide⟩
                  else
                    ⟨1, by decide⟩
                else
                  if i.val < 306 then
                    ⟨1, by decide⟩
                  else
                    ⟨65, by decide⟩
    else
      if i.val < 358 then
        if i.val < 332 then
          if i.val < 319 then
            if i.val < 313 then
              if i.val < 310 then
                if i.val < 308 then
                  ⟨66, by decide⟩
                else
                  if i.val < 309 then
                    ⟨67, by decide⟩
                  else
                    ⟨68, by decide⟩
              else
                if i.val < 311 then
                  ⟨69, by decide⟩
                else
                  if i.val < 312 then
                    ⟨70, by decide⟩
                  else
                    ⟨71, by decide⟩
            else
              if i.val < 316 then
                if i.val < 314 then
                  ⟨72, by decide⟩
                else
                  if i.val < 315 then
                    ⟨73, by decide⟩
                  else
                    ⟨18, by decide⟩
              else
                if i.val < 317 then
                  ⟨72, by decide⟩
                else
                  if i.val < 318 then
                    ⟨74, by decide⟩
                  else
                    ⟨18, by decide⟩
          else
            if i.val < 325 then
              if i.val < 322 then
                if i.val < 320 then
                  ⟨18, by decide⟩
                else
                  if i.val < 321 then
                    ⟨72, by decide⟩
                  else
                    ⟨16, by decide⟩
              else
                if i.val < 323 then
                  ⟨75, by decide⟩
                else
                  if i.val < 324 then
                    ⟨16, by decide⟩
                  else
                    ⟨76, by decide⟩
            else
              if i.val < 328 then
                if i.val < 326 then
                  ⟨77, by decide⟩
                else
                  if i.val < 327 then
                    ⟨78, by decide⟩
                  else
                    ⟨16, by decide⟩
              else
                if i.val < 330 then
                  if i.val < 329 then
                    ⟨79, by decide⟩
                  else
                    ⟨16, by decide⟩
                else
                  if i.val < 331 then
                    ⟨16, by decide⟩
                  else
                    ⟨80, by decide⟩
        else
          if i.val < 345 then
            if i.val < 338 then
              if i.val < 335 then
                if i.val < 333 then
                  ⟨81, by decide⟩
                else
                  if i.val < 334 then
                    ⟨19, by decide⟩
                  else
                    ⟨82, by decide⟩
              else
                if i.val < 336 then
                  ⟨83, by decide⟩
                else
                  if i.val < 337 then
                    ⟨19, by decide⟩
                  else
                    ⟨19, by decide⟩
            else
              if i.val < 341 then
                if i.val < 339 then
                  ⟨83, by decide⟩
                else
                  if i.val < 340 then
                    ⟨19, by decide⟩
                  else
                    ⟨19, by decide⟩
              else
                if i.val < 343 then
                  if i.val < 342 then
                    ⟨19, by decide⟩
                  else
                    ⟨83, by decide⟩
                else
                  if i.val < 344 then
                    ⟨19, by decide⟩
                  else
                    ⟨19, by decide⟩
          else
            if i.val < 351 then
              if i.val < 348 then
                if i.val < 346 then
                  ⟨19, by decide⟩
                else
                  if i.val < 347 then
                    ⟨83, by decide⟩
                  else
                    ⟨19, by decide⟩
              else
                if i.val < 349 then
                  ⟨19, by decide⟩
                else
                  if i.val < 350 then
                    ⟨19, by decide⟩
                  else
                    ⟨83, by decide⟩
            else
              if i.val < 354 then
                if i.val < 352 then
                  ⟨19, by decide⟩
                else
                  if i.val < 353 then
                    ⟨19, by decide⟩
                  else
                    ⟨19, by decide⟩
              else
                if i.val < 356 then
                  if i.val < 355 then
                    ⟨83, by decide⟩
                  else
                    ⟨19, by decide⟩
                else
                  if i.val < 357 then
                    ⟨19, by decide⟩
                  else
                    ⟨19, by decide⟩
      else
        if i.val < 384 then
          if i.val < 371 then
            if i.val < 364 then
              if i.val < 361 then
                if i.val < 359 then
                  ⟨84, by decide⟩
                else
                  if i.val < 360 then
                    ⟨85, by decide⟩
                  else
                    ⟨86, by decide⟩
              else
                if i.val < 362 then
                  ⟨87, by decide⟩
                else
                  if i.val < 363 then
                    ⟨88, by decide⟩
                  else
                    ⟨89, by decide⟩
            else
              if i.val < 367 then
                if i.val < 365 then
                  ⟨90, by decide⟩
                else
                  if i.val < 366 then
                    ⟨91, by decide⟩
                  else
                    ⟨92, by decide⟩
              else
                if i.val < 369 then
                  if i.val < 368 then
                    ⟨93, by decide⟩
                  else
                    ⟨93, by decide⟩
                else
                  if i.val < 370 then
                    ⟨94, by decide⟩
                  else
                    ⟨95, by decide⟩
          else
            if i.val < 377 then
              if i.val < 374 then
                if i.val < 372 then
                  ⟨96, by decide⟩
                else
                  if i.val < 373 then
                    ⟨91, by decide⟩
                  else
                    ⟨16, by decide⟩
              else
                if i.val < 375 then
                  ⟨97, by decide⟩
                else
                  if i.val < 376 then
                    ⟨16, by decide⟩
                  else
                    ⟨76, by decide⟩
            else
              if i.val < 380 then
                if i.val < 378 then
                  ⟨98, by decide⟩
                else
                  if i.val < 379 then
                    ⟨99, by decide⟩
                  else
                    ⟨16, by decide⟩
              else
                if i.val < 382 then
                  if i.val < 381 then
                    ⟨100, by decide⟩
                  else
                    ⟨16, by decide⟩
                else
                  if i.val < 383 then
                    ⟨16, by decide⟩
                  else
                    ⟨101, by decide⟩
        else
          if i.val < 397 then
            if i.val < 390 then
              if i.val < 387 then
                if i.val < 385 then
                  ⟨102, by decide⟩
                else
                  if i.val < 386 then
                    ⟨19, by decide⟩
                  else
                    ⟨80, by decide⟩
              else
                if i.val < 388 then
                  ⟨17, by decide⟩
                else
                  if i.val < 389 then
                    ⟨19, by decide⟩
                  else
                    ⟨19, by decide⟩
            else
              if i.val < 393 then
                if i.val < 391 then
                  ⟨17, by decide⟩
                else
                  if i.val < 392 then
                    ⟨19, by decide⟩
                  else
                    ⟨19, by decide⟩
              else
                if i.val < 395 then
                  if i.val < 394 then
                    ⟨19, by decide⟩
                  else
                    ⟨103, by decide⟩
                else
                  if i.val < 396 then
                    ⟨19, by decide⟩
                  else
                    ⟨19, by decide⟩
          else
            if i.val < 403 then
              if i.val < 400 then
                if i.val < 398 then
                  ⟨19, by decide⟩
                else
                  if i.val < 399 then
                    ⟨17, by decide⟩
                  else
                    ⟨19, by decide⟩
              else
                if i.val < 401 then
                  ⟨19, by decide⟩
                else
                  if i.val < 402 then
                    ⟨19, by decide⟩
                  else
                    ⟨17, by decide⟩
            else
              if i.val < 406 then
                if i.val < 404 then
                  ⟨19, by decide⟩
                else
                  if i.val < 405 then
                    ⟨19, by decide⟩
                  else
                    ⟨19, by decide⟩
              else
                if i.val < 408 then
                  if i.val < 407 then
                    ⟨17, by decide⟩
                  else
                    ⟨19, by decide⟩
                else
                  if i.val < 409 then
                    ⟨19, by decide⟩
                  else
                    ⟨19, by decide⟩

/-- Canonical representative equation index (`0..409`) for each class `0..103`. -/
def repOf (c : Fin 104) : Fin 410 :=
  if c.val < 52 then
    if c.val < 26 then
      if c.val < 13 then
        if c.val < 6 then
          if c.val < 3 then
            if c.val < 1 then
              ⟨0, by decide⟩
            else
              if c.val < 2 then
                ⟨1, by decide⟩
              else
                ⟨2, by decide⟩
          else
            if c.val < 4 then
              ⟨3, by decide⟩
            else
              if c.val < 5 then
                ⟨4, by decide⟩
              else
                ⟨7, by decide⟩
        else
          if c.val < 9 then
            if c.val < 7 then
              ⟨8, by decide⟩
            else
              if c.val < 8 then
                ⟨9, by decide⟩
              else
                ⟨12, by decide⟩
          else
            if c.val < 11 then
              if c.val < 10 then
                ⟨13, by decide⟩
              else
                ⟨15, by decide⟩
            else
              if c.val < 12 then
                ⟨22, by decide⟩
              else
                ⟨24, by decide⟩
      else
        if c.val < 19 then
          if c.val < 16 then
            if c.val < 14 then
              ⟨25, by decide⟩
            else
              if c.val < 15 then
                ⟨27, by decide⟩
              else
                ⟨30, by decide⟩
          else
            if c.val < 17 then
              ⟨37, by decide⟩
            else
              if c.val < 18 then
                ⟨38, by decide⟩
              else
                ⟨39, by decide⟩
        else
          if c.val < 22 then
            if c.val < 20 then
              ⟨40, by decide⟩
            else
              if c.val < 21 then
                ⟨42, by decide⟩
              else
                ⟨46, by decide⟩
          else
            if c.val < 24 then
              if c.val < 23 then
                ⟨47, by decide⟩
              else
                ⟨48, by decide⟩
            else
              if c.val < 25 then
                ⟨51, by decide⟩
              else
                ⟨52, by decide⟩
    else
      if c.val < 39 then
        if c.val < 32 then
          if c.val < 29 then
            if c.val < 27 then
              ⟨54, by decide⟩
            else
              if c.val < 28 then
                ⟨61, by decide⟩
              else
                ⟨62, by decide⟩
          else
            if c.val < 30 then
              ⟨64, by decide⟩
            else
              if c.val < 31 then
                ⟨71, by decide⟩
              else
                ⟨72, by decide⟩
        else
          if c.val < 35 then
            if c.val < 33 then
              ⟨74, by decide⟩
            else
              if c.val < 34 then
                ⟨100, by decide⟩
              else
                ⟨101, by decide⟩
          else
            if c.val < 37 then
              if c.val < 36 then
                ⟨103, by decide⟩
              else
                ⟨116, by decide⟩
            else
              if c.val < 38 then
                ⟨117, by decide⟩
              else
                ⟨123, by decide⟩
      else
        if c.val < 45 then
          if c.val < 42 then
            if c.val < 40 then
              ⟨137, by decide⟩
            else
              if c.val < 41 then
                ⟨158, by decide⟩
              else
                ⟨160, by decide⟩
          else
            if c.val < 43 then
              ⟨161, by decide⟩
            else
              if c.val < 44 then
                ⟨165, by decide⟩
              else
                ⟨166, by decide⟩
        else
          if c.val < 48 then
            if c.val < 46 then
              ⟨202, by decide⟩
            else
              if c.val < 47 then
                ⟨204, by decide⟩
              else
                ⟨205, by decide⟩
          else
            if c.val < 50 then
              if c.val < 49 then
                ⟨207, by decide⟩
              else
                ⟨208, by decide⟩
            else
              if c.val < 51 then
                ⟨210, by decide⟩
              else
                ⟨217, by decide⟩
  else
    if c.val < 78 then
      if c.val < 65 then
        if c.val < 58 then
          if c.val < 55 then
            if c.val < 53 then
              ⟨220, by decide⟩
            else
              if c.val < 54 then
                ⟨223, by decide⟩
              else
                ⟨227, by decide⟩
          else
            if c.val < 56 then
              ⟨230, by decide⟩
            else
              if c.val < 57 then
                ⟨237, by decide⟩
              else
                ⟨256, by decide⟩
        else
          if c.val < 61 then
            if c.val < 59 then
              ⟨259, by decide⟩
            else
              if c.val < 60 then
                ⟨262, by decide⟩
              else
                ⟨263, by decide⟩
          else
            if c.val < 63 then
              if c.val < 62 then
                ⟨265, by decide⟩
              else
                ⟨269, by decide⟩
            else
              if c.val < 64 then
                ⟨270, by decide⟩
              else
                ⟨272, by decide⟩
      else
        if c.val < 71 then
          if c.val < 68 then
            if c.val < 66 then
              ⟨306, by decide⟩
            else
              if c.val < 67 then
                ⟨307, by decide⟩
              else
                ⟨308, by decide⟩
          else
            if c.val < 69 then
              ⟨309, by decide⟩
            else
              if c.val < 70 then
                ⟨310, by decide⟩
              else
                ⟨311, by decide⟩
        else
          if c.val < 74 then
            if c.val < 72 then
              ⟨312, by decide⟩
            else
              if c.val < 73 then
                ⟨313, by decide⟩
              else
                ⟨314, by decide⟩
          else
            if c.val < 76 then
              if c.val < 75 then
                ⟨317, by decide⟩
              else
                ⟨322, by decide⟩
            else
              if c.val < 77 then
                ⟨324, by decide⟩
              else
                ⟨325, by decide⟩
    else
      if c.val < 91 then
        if c.val < 84 then
          if c.val < 81 then
            if c.val < 79 then
              ⟨326, by decide⟩
            else
              if c.val < 80 then
                ⟨328, by decide⟩
              else
                ⟨331, by decide⟩
          else
            if c.val < 82 then
              ⟨332, by decide⟩
            else
              if c.val < 83 then
                ⟨334, by decide⟩
              else
                ⟨335, by decide⟩
        else
          if c.val < 87 then
            if c.val < 85 then
              ⟨358, by decide⟩
            else
              if c.val < 86 then
                ⟨359, by decide⟩
              else
                ⟨360, by decide⟩
          else
            if c.val < 89 then
              if c.val < 88 then
                ⟨361, by decide⟩
              else
                ⟨362, by decide⟩
            else
              if c.val < 90 then
                ⟨363, by decide⟩
              else
                ⟨364, by decide⟩
      else
        if c.val < 97 then
          if c.val < 94 then
            if c.val < 92 then
              ⟨365, by decide⟩
            else
              if c.val < 93 then
                ⟨366, by decide⟩
              else
                ⟨367, by decide⟩
          else
            if c.val < 95 then
              ⟨369, by decide⟩
            else
              if c.val < 96 then
                ⟨370, by decide⟩
              else
                ⟨371, by decide⟩
        else
          if c.val < 100 then
            if c.val < 98 then
              ⟨374, by decide⟩
            else
              if c.val < 99 then
                ⟨377, by decide⟩
              else
                ⟨378, by decide⟩
          else
            if c.val < 102 then
              if c.val < 101 then
                ⟨380, by decide⟩
              else
                ⟨383, by decide⟩
            else
              if c.val < 103 then
                ⟨384, by decide⟩
              else
                ⟨394, by decide⟩

theorem classEquiv_0 : FinImplies Eq0 Eq0 ∧ FinImplies Eq0 Eq0 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_1 : FinImplies Eq1 Eq1 ∧ FinImplies Eq1 Eq1 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_2 : FinImplies Eq2 Eq2 ∧ FinImplies Eq2 Eq2 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_3 : FinImplies Eq3 Eq3 ∧ FinImplies Eq3 Eq3 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_4 : FinImplies Eq4 Eq4 ∧ FinImplies Eq4 Eq4 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_5 : FinImplies Eq5 Eq1 ∧ FinImplies Eq1 Eq5 :=
  ⟨atomic_5_1.toFin, atomic_1_5.toFin⟩
theorem classEquiv_6 : FinImplies Eq6 Eq1 ∧ FinImplies Eq1 Eq6 :=
  ⟨atomic_6_1.toFin, atomic_1_6.toFin⟩
theorem classEquiv_7 : FinImplies Eq7 Eq7 ∧ FinImplies Eq7 Eq7 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_8 : FinImplies Eq8 Eq8 ∧ FinImplies Eq8 Eq8 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_9 : FinImplies Eq9 Eq9 ∧ FinImplies Eq9 Eq9 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_10 : FinImplies Eq10 Eq3 ∧ FinImplies Eq3 Eq10 :=
  ⟨atomic_10_3.toFin, atomic_3_10.toFin⟩
theorem classEquiv_11 : FinImplies Eq11 Eq3 ∧ FinImplies Eq3 Eq11 :=
  ⟨atomic_11_3.toFin, atomic_3_11.toFin⟩
theorem classEquiv_12 : FinImplies Eq12 Eq12 ∧ FinImplies Eq12 Eq12 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_13 : FinImplies Eq13 Eq13 ∧ FinImplies Eq13 Eq13 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_14 : FinImplies Eq14 Eq1 ∧ FinImplies Eq1 Eq14 :=
  ⟨atomic_14_1.toFin, atomic_1_14.toFin⟩
theorem classEquiv_15 : FinImplies Eq15 Eq15 ∧ FinImplies Eq15 Eq15 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_16 : FinImplies Eq16 Eq1 ∧ FinImplies Eq1 Eq16 :=
  ⟨atomic_16_1.toFin, atomic_1_16.toFin⟩
theorem classEquiv_17 : FinImplies Eq17 Eq1 ∧ FinImplies Eq1 Eq17 :=
  ⟨atomic_17_1.toFin, atomic_1_17.toFin⟩
theorem classEquiv_18 : FinImplies Eq18 Eq12 ∧ FinImplies Eq12 Eq18 :=
  ⟨atomic_18_12.toFin, atomic_12_18.toFin⟩
theorem classEquiv_19 : FinImplies Eq19 Eq1 ∧ FinImplies Eq1 Eq19 :=
  ⟨atomic_19_1.toFin, atomic_1_19.toFin⟩
theorem classEquiv_20 : FinImplies Eq20 Eq1 ∧ FinImplies Eq1 Eq20 :=
  ⟨atomic_20_1.toFin, atomic_1_20.toFin⟩
theorem classEquiv_21 : FinImplies Eq21 Eq1 ∧ FinImplies Eq1 Eq21 :=
  ⟨atomic_21_1.toFin, atomic_1_21.toFin⟩
theorem classEquiv_22 : FinImplies Eq22 Eq22 ∧ FinImplies Eq22 Eq22 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_23 : FinImplies Eq23 Eq3 ∧ FinImplies Eq3 Eq23 :=
  ⟨atomic_23_3.toFin, atomic_3_23.toFin⟩
theorem classEquiv_24 : FinImplies Eq24 Eq24 ∧ FinImplies Eq24 Eq24 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_25 : FinImplies Eq25 Eq25 ∧ FinImplies Eq25 Eq25 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_26 : FinImplies Eq26 Eq3 ∧ FinImplies Eq3 Eq26 :=
  ⟨atomic_26_3.toFin, atomic_3_26.toFin⟩
theorem classEquiv_27 : FinImplies Eq27 Eq27 ∧ FinImplies Eq27 Eq27 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_28 : FinImplies Eq28 Eq13 ∧ FinImplies Eq13 Eq28 :=
  ⟨atomic_28_13.toFin, atomic_13_28.toFin⟩
theorem classEquiv_29 : FinImplies Eq29 Eq1 ∧ FinImplies Eq1 Eq29 :=
  ⟨atomic_29_1.toFin, atomic_1_29.toFin⟩
theorem classEquiv_30 : FinImplies Eq30 Eq30 ∧ FinImplies Eq30 Eq30 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_31 : FinImplies Eq31 Eq1 ∧ FinImplies Eq1 Eq31 :=
  ⟨atomic_31_1.toFin, atomic_1_31.toFin⟩
theorem classEquiv_32 : FinImplies Eq32 Eq1 ∧ FinImplies Eq1 Eq32 :=
  ⟨atomic_32_1.toFin, atomic_1_32.toFin⟩
theorem classEquiv_33 : FinImplies Eq33 Eq4 ∧ FinImplies Eq4 Eq33 :=
  ⟨atomic_33_4.toFin, atomic_4_33.toFin⟩
theorem classEquiv_34 : FinImplies Eq34 Eq1 ∧ FinImplies Eq1 Eq34 :=
  ⟨atomic_34_1.toFin, atomic_1_34.toFin⟩
theorem classEquiv_35 : FinImplies Eq35 Eq1 ∧ FinImplies Eq1 Eq35 :=
  ⟨atomic_35_1.toFin, atomic_1_35.toFin⟩
theorem classEquiv_36 : FinImplies Eq36 Eq1 ∧ FinImplies Eq1 Eq36 :=
  ⟨atomic_36_1.toFin, atomic_1_36.toFin⟩
theorem classEquiv_37 : FinImplies Eq37 Eq37 ∧ FinImplies Eq37 Eq37 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_38 : FinImplies Eq38 Eq38 ∧ FinImplies Eq38 Eq38 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_39 : FinImplies Eq39 Eq39 ∧ FinImplies Eq39 Eq39 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_40 : FinImplies Eq40 Eq40 ∧ FinImplies Eq40 Eq40 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_41 : FinImplies Eq41 Eq37 ∧ FinImplies Eq37 Eq41 :=
  ⟨atomic_41_37.toFin, atomic_37_41.toFin⟩
theorem classEquiv_42 : FinImplies Eq42 Eq42 ∧ FinImplies Eq42 Eq42 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_43 : FinImplies Eq43 Eq40 ∧ FinImplies Eq40 Eq43 :=
  ⟨atomic_43_40.toFin, atomic_40_43.toFin⟩
theorem classEquiv_44 : FinImplies Eq44 Eq38 ∧ FinImplies Eq38 Eq44 :=
  ⟨atomic_44_38.toFin, atomic_38_44.toFin⟩
theorem classEquiv_45 : FinImplies Eq45 Eq40 ∧ FinImplies Eq40 Eq45 :=
  ⟨atomic_45_40.toFin, atomic_40_45.toFin⟩
theorem classEquiv_46 : FinImplies Eq46 Eq46 ∧ FinImplies Eq46 Eq46 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_47 : FinImplies Eq47 Eq47 ∧ FinImplies Eq47 Eq47 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_48 : FinImplies Eq48 Eq48 ∧ FinImplies Eq48 Eq48 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_49 : FinImplies Eq49 Eq8 ∧ FinImplies Eq8 Eq49 :=
  ⟨atomic_49_8.toFin, atomic_8_49.toFin⟩
theorem classEquiv_50 : FinImplies Eq50 Eq8 ∧ FinImplies Eq8 Eq50 :=
  ⟨atomic_50_8.toFin, atomic_8_50.toFin⟩
theorem classEquiv_51 : FinImplies Eq51 Eq51 ∧ FinImplies Eq51 Eq51 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_52 : FinImplies Eq52 Eq52 ∧ FinImplies Eq52 Eq52 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_53 : FinImplies Eq53 Eq3 ∧ FinImplies Eq3 Eq53 :=
  ⟨atomic_53_3.toFin, atomic_3_53.toFin⟩
theorem classEquiv_54 : FinImplies Eq54 Eq54 ∧ FinImplies Eq54 Eq54 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_55 : FinImplies Eq55 Eq3 ∧ FinImplies Eq3 Eq55 :=
  ⟨atomic_55_3.toFin, atomic_3_55.toFin⟩
theorem classEquiv_56 : FinImplies Eq56 Eq3 ∧ FinImplies Eq3 Eq56 :=
  ⟨atomic_56_3.toFin, atomic_3_56.toFin⟩
theorem classEquiv_57 : FinImplies Eq57 Eq51 ∧ FinImplies Eq51 Eq57 :=
  ⟨atomic_57_51.toFin, atomic_51_57.toFin⟩
theorem classEquiv_58 : FinImplies Eq58 Eq3 ∧ FinImplies Eq3 Eq58 :=
  ⟨atomic_58_3.toFin, atomic_3_58.toFin⟩
theorem classEquiv_59 : FinImplies Eq59 Eq3 ∧ FinImplies Eq3 Eq59 :=
  ⟨atomic_59_3.toFin, atomic_3_59.toFin⟩
theorem classEquiv_60 : FinImplies Eq60 Eq3 ∧ FinImplies Eq3 Eq60 :=
  ⟨atomic_60_3.toFin, atomic_3_60.toFin⟩
theorem classEquiv_61 : FinImplies Eq61 Eq61 ∧ FinImplies Eq61 Eq61 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_62 : FinImplies Eq62 Eq62 ∧ FinImplies Eq62 Eq62 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_63 : FinImplies Eq63 Eq1 ∧ FinImplies Eq1 Eq63 :=
  ⟨atomic_63_1.toFin, atomic_1_63.toFin⟩
theorem classEquiv_64 : FinImplies Eq64 Eq64 ∧ FinImplies Eq64 Eq64 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_65 : FinImplies Eq65 Eq13 ∧ FinImplies Eq13 Eq65 :=
  ⟨atomic_65_13.toFin, atomic_13_65.toFin⟩
theorem classEquiv_66 : FinImplies Eq66 Eq1 ∧ FinImplies Eq1 Eq66 :=
  ⟨atomic_66_1.toFin, atomic_1_66.toFin⟩
theorem classEquiv_67 : FinImplies Eq67 Eq61 ∧ FinImplies Eq61 Eq67 :=
  ⟨atomic_67_61.toFin, atomic_61_67.toFin⟩
theorem classEquiv_68 : FinImplies Eq68 Eq1 ∧ FinImplies Eq1 Eq68 :=
  ⟨atomic_68_1.toFin, atomic_1_68.toFin⟩
theorem classEquiv_69 : FinImplies Eq69 Eq1 ∧ FinImplies Eq1 Eq69 :=
  ⟨atomic_69_1.toFin, atomic_1_69.toFin⟩
theorem classEquiv_70 : FinImplies Eq70 Eq1 ∧ FinImplies Eq1 Eq70 :=
  ⟨atomic_70_1.toFin, atomic_1_70.toFin⟩
theorem classEquiv_71 : FinImplies Eq71 Eq71 ∧ FinImplies Eq71 Eq71 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_72 : FinImplies Eq72 Eq72 ∧ FinImplies Eq72 Eq72 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_73 : FinImplies Eq73 Eq1 ∧ FinImplies Eq1 Eq73 :=
  ⟨atomic_73_1.toFin, atomic_1_73.toFin⟩
theorem classEquiv_74 : FinImplies Eq74 Eq74 ∧ FinImplies Eq74 Eq74 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_75 : FinImplies Eq75 Eq1 ∧ FinImplies Eq1 Eq75 :=
  ⟨atomic_75_1.toFin, atomic_1_75.toFin⟩
theorem classEquiv_76 : FinImplies Eq76 Eq1 ∧ FinImplies Eq1 Eq76 :=
  ⟨atomic_76_1.toFin, atomic_1_76.toFin⟩
theorem classEquiv_77 : FinImplies Eq77 Eq61 ∧ FinImplies Eq61 Eq77 :=
  ⟨atomic_77_61.toFin, atomic_61_77.toFin⟩
theorem classEquiv_78 : FinImplies Eq78 Eq1 ∧ FinImplies Eq1 Eq78 :=
  ⟨atomic_78_1.toFin, atomic_1_78.toFin⟩
theorem classEquiv_79 : FinImplies Eq79 Eq1 ∧ FinImplies Eq1 Eq79 :=
  ⟨atomic_79_1.toFin, atomic_1_79.toFin⟩
theorem classEquiv_80 : FinImplies Eq80 Eq1 ∧ FinImplies Eq1 Eq80 :=
  ⟨atomic_80_1.toFin, atomic_1_80.toFin⟩
theorem classEquiv_81 : FinImplies Eq81 Eq61 ∧ FinImplies Eq61 Eq81 :=
  ⟨atomic_81_61.toFin, atomic_61_81.toFin⟩
theorem classEquiv_82 : FinImplies Eq82 Eq1 ∧ FinImplies Eq1 Eq82 :=
  ⟨atomic_82_1.toFin, atomic_1_82.toFin⟩
theorem classEquiv_83 : FinImplies Eq83 Eq1 ∧ FinImplies Eq1 Eq83 :=
  ⟨atomic_83_1.toFin, atomic_1_83.toFin⟩
theorem classEquiv_84 : FinImplies Eq84 Eq1 ∧ FinImplies Eq1 Eq84 :=
  ⟨atomic_84_1.toFin, atomic_1_84.toFin⟩
theorem classEquiv_85 : FinImplies Eq85 Eq61 ∧ FinImplies Eq61 Eq85 :=
  ⟨atomic_85_61.toFin, atomic_61_85.toFin⟩
theorem classEquiv_86 : FinImplies Eq86 Eq1 ∧ FinImplies Eq1 Eq86 :=
  ⟨atomic_86_1.toFin, atomic_1_86.toFin⟩
theorem classEquiv_87 : FinImplies Eq87 Eq1 ∧ FinImplies Eq1 Eq87 :=
  ⟨atomic_87_1.toFin, atomic_1_87.toFin⟩
theorem classEquiv_88 : FinImplies Eq88 Eq1 ∧ FinImplies Eq1 Eq88 :=
  ⟨atomic_88_1.toFin, atomic_1_88.toFin⟩
theorem classEquiv_89 : FinImplies Eq89 Eq61 ∧ FinImplies Eq61 Eq89 :=
  ⟨atomic_89_61.toFin, atomic_61_89.toFin⟩
theorem classEquiv_90 : FinImplies Eq90 Eq1 ∧ FinImplies Eq1 Eq90 :=
  ⟨atomic_90_1.toFin, atomic_1_90.toFin⟩
theorem classEquiv_91 : FinImplies Eq91 Eq1 ∧ FinImplies Eq1 Eq91 :=
  ⟨atomic_91_1.toFin, atomic_1_91.toFin⟩
theorem classEquiv_92 : FinImplies Eq92 Eq1 ∧ FinImplies Eq1 Eq92 :=
  ⟨atomic_92_1.toFin, atomic_1_92.toFin⟩
theorem classEquiv_93 : FinImplies Eq93 Eq61 ∧ FinImplies Eq61 Eq93 :=
  ⟨atomic_93_61.toFin, atomic_61_93.toFin⟩
theorem classEquiv_94 : FinImplies Eq94 Eq1 ∧ FinImplies Eq1 Eq94 :=
  ⟨atomic_94_1.toFin, atomic_1_94.toFin⟩
theorem classEquiv_95 : FinImplies Eq95 Eq1 ∧ FinImplies Eq1 Eq95 :=
  ⟨atomic_95_1.toFin, atomic_1_95.toFin⟩
theorem classEquiv_96 : FinImplies Eq96 Eq1 ∧ FinImplies Eq1 Eq96 :=
  ⟨atomic_96_1.toFin, atomic_1_96.toFin⟩
theorem classEquiv_97 : FinImplies Eq97 Eq1 ∧ FinImplies Eq1 Eq97 :=
  ⟨atomic_97_1.toFin, atomic_1_97.toFin⟩
theorem classEquiv_98 : FinImplies Eq98 Eq7 ∧ FinImplies Eq7 Eq98 :=
  ⟨atomic_98_7.toFin, atomic_7_98.toFin⟩
theorem classEquiv_99 : FinImplies Eq99 Eq8 ∧ FinImplies Eq8 Eq99 :=
  ⟨atomic_99_8.toFin, atomic_8_99.toFin⟩
theorem classEquiv_100 : FinImplies Eq100 Eq100 ∧ FinImplies Eq100 Eq100 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_101 : FinImplies Eq101 Eq101 ∧ FinImplies Eq101 Eq101 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_102 : FinImplies Eq102 Eq8 ∧ FinImplies Eq8 Eq102 :=
  ⟨atomic_102_8.toFin, atomic_8_102.toFin⟩
theorem classEquiv_103 : FinImplies Eq103 Eq103 ∧ FinImplies Eq103 Eq103 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_104 : FinImplies Eq104 Eq52 ∧ FinImplies Eq52 Eq104 :=
  ⟨atomic_104_52.toFin, atomic_52_104.toFin⟩
theorem classEquiv_105 : FinImplies Eq105 Eq3 ∧ FinImplies Eq3 Eq105 :=
  ⟨atomic_105_3.toFin, atomic_3_105.toFin⟩
theorem classEquiv_106 : FinImplies Eq106 Eq9 ∧ FinImplies Eq9 Eq106 :=
  ⟨atomic_106_9.toFin, atomic_9_106.toFin⟩
theorem classEquiv_107 : FinImplies Eq107 Eq3 ∧ FinImplies Eq3 Eq107 :=
  ⟨atomic_107_3.toFin, atomic_3_107.toFin⟩
theorem classEquiv_108 : FinImplies Eq108 Eq3 ∧ FinImplies Eq3 Eq108 :=
  ⟨atomic_108_3.toFin, atomic_3_108.toFin⟩
theorem classEquiv_109 : FinImplies Eq109 Eq9 ∧ FinImplies Eq9 Eq109 :=
  ⟨atomic_109_9.toFin, atomic_9_109.toFin⟩
theorem classEquiv_110 : FinImplies Eq110 Eq3 ∧ FinImplies Eq3 Eq110 :=
  ⟨atomic_110_3.toFin, atomic_3_110.toFin⟩
theorem classEquiv_111 : FinImplies Eq111 Eq3 ∧ FinImplies Eq3 Eq111 :=
  ⟨atomic_111_3.toFin, atomic_3_111.toFin⟩
theorem classEquiv_112 : FinImplies Eq112 Eq3 ∧ FinImplies Eq3 Eq112 :=
  ⟨atomic_112_3.toFin, atomic_3_112.toFin⟩
theorem classEquiv_113 : FinImplies Eq113 Eq12 ∧ FinImplies Eq12 Eq113 :=
  ⟨atomic_113_12.toFin, atomic_12_113.toFin⟩
theorem classEquiv_114 : FinImplies Eq114 Eq13 ∧ FinImplies Eq13 Eq114 :=
  ⟨atomic_114_13.toFin, atomic_13_114.toFin⟩
theorem classEquiv_115 : FinImplies Eq115 Eq1 ∧ FinImplies Eq1 Eq115 :=
  ⟨atomic_115_1.toFin, atomic_1_115.toFin⟩
theorem classEquiv_116 : FinImplies Eq116 Eq116 ∧ FinImplies Eq116 Eq116 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_117 : FinImplies Eq117 Eq117 ∧ FinImplies Eq117 Eq117 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_118 : FinImplies Eq118 Eq1 ∧ FinImplies Eq1 Eq118 :=
  ⟨atomic_118_1.toFin, atomic_1_118.toFin⟩
theorem classEquiv_119 : FinImplies Eq119 Eq12 ∧ FinImplies Eq12 Eq119 :=
  ⟨atomic_119_12.toFin, atomic_12_119.toFin⟩
theorem classEquiv_120 : FinImplies Eq120 Eq1 ∧ FinImplies Eq1 Eq120 :=
  ⟨atomic_120_1.toFin, atomic_1_120.toFin⟩
theorem classEquiv_121 : FinImplies Eq121 Eq1 ∧ FinImplies Eq1 Eq121 :=
  ⟨atomic_121_1.toFin, atomic_1_121.toFin⟩
theorem classEquiv_122 : FinImplies Eq122 Eq1 ∧ FinImplies Eq1 Eq122 :=
  ⟨atomic_122_1.toFin, atomic_1_122.toFin⟩
theorem classEquiv_123 : FinImplies Eq123 Eq123 ∧ FinImplies Eq123 Eq123 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_124 : FinImplies Eq124 Eq72 ∧ FinImplies Eq72 Eq124 :=
  ⟨atomic_124_72.toFin, atomic_72_124.toFin⟩
theorem classEquiv_125 : FinImplies Eq125 Eq1 ∧ FinImplies Eq1 Eq125 :=
  ⟨atomic_125_1.toFin, atomic_1_125.toFin⟩
theorem classEquiv_126 : FinImplies Eq126 Eq15 ∧ FinImplies Eq15 Eq126 :=
  ⟨atomic_126_15.toFin, atomic_15_126.toFin⟩
theorem classEquiv_127 : FinImplies Eq127 Eq1 ∧ FinImplies Eq1 Eq127 :=
  ⟨atomic_127_1.toFin, atomic_1_127.toFin⟩
theorem classEquiv_128 : FinImplies Eq128 Eq1 ∧ FinImplies Eq1 Eq128 :=
  ⟨atomic_128_1.toFin, atomic_1_128.toFin⟩
theorem classEquiv_129 : FinImplies Eq129 Eq12 ∧ FinImplies Eq12 Eq129 :=
  ⟨atomic_129_12.toFin, atomic_12_129.toFin⟩
theorem classEquiv_130 : FinImplies Eq130 Eq1 ∧ FinImplies Eq1 Eq130 :=
  ⟨atomic_130_1.toFin, atomic_1_130.toFin⟩
theorem classEquiv_131 : FinImplies Eq131 Eq1 ∧ FinImplies Eq1 Eq131 :=
  ⟨atomic_131_1.toFin, atomic_1_131.toFin⟩
theorem classEquiv_132 : FinImplies Eq132 Eq1 ∧ FinImplies Eq1 Eq132 :=
  ⟨atomic_132_1.toFin, atomic_1_132.toFin⟩
theorem classEquiv_133 : FinImplies Eq133 Eq12 ∧ FinImplies Eq12 Eq133 :=
  ⟨atomic_133_12.toFin, atomic_12_133.toFin⟩
theorem classEquiv_134 : FinImplies Eq134 Eq1 ∧ FinImplies Eq1 Eq134 :=
  ⟨atomic_134_1.toFin, atomic_1_134.toFin⟩
theorem classEquiv_135 : FinImplies Eq135 Eq1 ∧ FinImplies Eq1 Eq135 :=
  ⟨atomic_135_1.toFin, atomic_1_135.toFin⟩
theorem classEquiv_136 : FinImplies Eq136 Eq1 ∧ FinImplies Eq1 Eq136 :=
  ⟨atomic_136_1.toFin, atomic_1_136.toFin⟩
theorem classEquiv_137 : FinImplies Eq137 Eq137 ∧ FinImplies Eq137 Eq137 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_138 : FinImplies Eq138 Eq1 ∧ FinImplies Eq1 Eq138 :=
  ⟨atomic_138_1.toFin, atomic_1_138.toFin⟩
theorem classEquiv_139 : FinImplies Eq139 Eq1 ∧ FinImplies Eq1 Eq139 :=
  ⟨atomic_139_1.toFin, atomic_1_139.toFin⟩
theorem classEquiv_140 : FinImplies Eq140 Eq1 ∧ FinImplies Eq1 Eq140 :=
  ⟨atomic_140_1.toFin, atomic_1_140.toFin⟩
theorem classEquiv_141 : FinImplies Eq141 Eq12 ∧ FinImplies Eq12 Eq141 :=
  ⟨atomic_141_12.toFin, atomic_12_141.toFin⟩
theorem classEquiv_142 : FinImplies Eq142 Eq1 ∧ FinImplies Eq1 Eq142 :=
  ⟨atomic_142_1.toFin, atomic_1_142.toFin⟩
theorem classEquiv_143 : FinImplies Eq143 Eq1 ∧ FinImplies Eq1 Eq143 :=
  ⟨atomic_143_1.toFin, atomic_1_143.toFin⟩
theorem classEquiv_144 : FinImplies Eq144 Eq1 ∧ FinImplies Eq1 Eq144 :=
  ⟨atomic_144_1.toFin, atomic_1_144.toFin⟩
theorem classEquiv_145 : FinImplies Eq145 Eq12 ∧ FinImplies Eq12 Eq145 :=
  ⟨atomic_145_12.toFin, atomic_12_145.toFin⟩
theorem classEquiv_146 : FinImplies Eq146 Eq1 ∧ FinImplies Eq1 Eq146 :=
  ⟨atomic_146_1.toFin, atomic_1_146.toFin⟩
theorem classEquiv_147 : FinImplies Eq147 Eq1 ∧ FinImplies Eq1 Eq147 :=
  ⟨atomic_147_1.toFin, atomic_1_147.toFin⟩
theorem classEquiv_148 : FinImplies Eq148 Eq1 ∧ FinImplies Eq1 Eq148 :=
  ⟨atomic_148_1.toFin, atomic_1_148.toFin⟩
theorem classEquiv_149 : FinImplies Eq149 Eq1 ∧ FinImplies Eq1 Eq149 :=
  ⟨atomic_149_1.toFin, atomic_1_149.toFin⟩
theorem classEquiv_150 : FinImplies Eq150 Eq7 ∧ FinImplies Eq7 Eq150 :=
  ⟨atomic_150_7.toFin, atomic_7_150.toFin⟩
theorem classEquiv_151 : FinImplies Eq151 Eq8 ∧ FinImplies Eq8 Eq151 :=
  ⟨atomic_151_8.toFin, atomic_8_151.toFin⟩
theorem classEquiv_152 : FinImplies Eq152 Eq9 ∧ FinImplies Eq9 Eq152 :=
  ⟨atomic_152_9.toFin, atomic_9_152.toFin⟩
theorem classEquiv_153 : FinImplies Eq153 Eq3 ∧ FinImplies Eq3 Eq153 :=
  ⟨atomic_153_3.toFin, atomic_3_153.toFin⟩
theorem classEquiv_154 : FinImplies Eq154 Eq3 ∧ FinImplies Eq3 Eq154 :=
  ⟨atomic_154_3.toFin, atomic_3_154.toFin⟩
theorem classEquiv_155 : FinImplies Eq155 Eq9 ∧ FinImplies Eq9 Eq155 :=
  ⟨atomic_155_9.toFin, atomic_9_155.toFin⟩
theorem classEquiv_156 : FinImplies Eq156 Eq3 ∧ FinImplies Eq3 Eq156 :=
  ⟨atomic_156_3.toFin, atomic_3_156.toFin⟩
theorem classEquiv_157 : FinImplies Eq157 Eq3 ∧ FinImplies Eq3 Eq157 :=
  ⟨atomic_157_3.toFin, atomic_3_157.toFin⟩
theorem classEquiv_158 : FinImplies Eq158 Eq158 ∧ FinImplies Eq158 Eq158 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_159 : FinImplies Eq159 Eq25 ∧ FinImplies Eq25 Eq159 :=
  ⟨atomic_159_25.toFin, atomic_25_159.toFin⟩
theorem classEquiv_160 : FinImplies Eq160 Eq160 ∧ FinImplies Eq160 Eq160 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_161 : FinImplies Eq161 Eq161 ∧ FinImplies Eq161 Eq161 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_162 : FinImplies Eq162 Eq3 ∧ FinImplies Eq3 Eq162 :=
  ⟨atomic_162_3.toFin, atomic_3_162.toFin⟩
theorem classEquiv_163 : FinImplies Eq163 Eq3 ∧ FinImplies Eq3 Eq163 :=
  ⟨atomic_163_3.toFin, atomic_3_163.toFin⟩
theorem classEquiv_164 : FinImplies Eq164 Eq3 ∧ FinImplies Eq3 Eq164 :=
  ⟨atomic_164_3.toFin, atomic_3_164.toFin⟩
theorem classEquiv_165 : FinImplies Eq165 Eq165 ∧ FinImplies Eq165 Eq165 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_166 : FinImplies Eq166 Eq166 ∧ FinImplies Eq166 Eq166 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_167 : FinImplies Eq167 Eq1 ∧ FinImplies Eq1 Eq167 :=
  ⟨atomic_167_1.toFin, atomic_1_167.toFin⟩
theorem classEquiv_168 : FinImplies Eq168 Eq12 ∧ FinImplies Eq12 Eq168 :=
  ⟨atomic_168_12.toFin, atomic_12_168.toFin⟩
theorem classEquiv_169 : FinImplies Eq169 Eq13 ∧ FinImplies Eq13 Eq169 :=
  ⟨atomic_169_13.toFin, atomic_13_169.toFin⟩
theorem classEquiv_170 : FinImplies Eq170 Eq1 ∧ FinImplies Eq1 Eq170 :=
  ⟨atomic_170_1.toFin, atomic_1_170.toFin⟩
theorem classEquiv_171 : FinImplies Eq171 Eq12 ∧ FinImplies Eq12 Eq171 :=
  ⟨atomic_171_12.toFin, atomic_12_171.toFin⟩
theorem classEquiv_172 : FinImplies Eq172 Eq1 ∧ FinImplies Eq1 Eq172 :=
  ⟨atomic_172_1.toFin, atomic_1_172.toFin⟩
theorem classEquiv_173 : FinImplies Eq173 Eq1 ∧ FinImplies Eq1 Eq173 :=
  ⟨atomic_173_1.toFin, atomic_1_173.toFin⟩
theorem classEquiv_174 : FinImplies Eq174 Eq1 ∧ FinImplies Eq1 Eq174 :=
  ⟨atomic_174_1.toFin, atomic_1_174.toFin⟩
theorem classEquiv_175 : FinImplies Eq175 Eq12 ∧ FinImplies Eq12 Eq175 :=
  ⟨atomic_175_12.toFin, atomic_12_175.toFin⟩
theorem classEquiv_176 : FinImplies Eq176 Eq13 ∧ FinImplies Eq13 Eq176 :=
  ⟨atomic_176_13.toFin, atomic_13_176.toFin⟩
theorem classEquiv_177 : FinImplies Eq177 Eq1 ∧ FinImplies Eq1 Eq177 :=
  ⟨atomic_177_1.toFin, atomic_1_177.toFin⟩
theorem classEquiv_178 : FinImplies Eq178 Eq15 ∧ FinImplies Eq15 Eq178 :=
  ⟨atomic_178_15.toFin, atomic_15_178.toFin⟩
theorem classEquiv_179 : FinImplies Eq179 Eq1 ∧ FinImplies Eq1 Eq179 :=
  ⟨atomic_179_1.toFin, atomic_1_179.toFin⟩
theorem classEquiv_180 : FinImplies Eq180 Eq1 ∧ FinImplies Eq1 Eq180 :=
  ⟨atomic_180_1.toFin, atomic_1_180.toFin⟩
theorem classEquiv_181 : FinImplies Eq181 Eq12 ∧ FinImplies Eq12 Eq181 :=
  ⟨atomic_181_12.toFin, atomic_12_181.toFin⟩
theorem classEquiv_182 : FinImplies Eq182 Eq1 ∧ FinImplies Eq1 Eq182 :=
  ⟨atomic_182_1.toFin, atomic_1_182.toFin⟩
theorem classEquiv_183 : FinImplies Eq183 Eq1 ∧ FinImplies Eq1 Eq183 :=
  ⟨atomic_183_1.toFin, atomic_1_183.toFin⟩
theorem classEquiv_184 : FinImplies Eq184 Eq1 ∧ FinImplies Eq1 Eq184 :=
  ⟨atomic_184_1.toFin, atomic_1_184.toFin⟩
theorem classEquiv_185 : FinImplies Eq185 Eq12 ∧ FinImplies Eq12 Eq185 :=
  ⟨atomic_185_12.toFin, atomic_12_185.toFin⟩
theorem classEquiv_186 : FinImplies Eq186 Eq1 ∧ FinImplies Eq1 Eq186 :=
  ⟨atomic_186_1.toFin, atomic_1_186.toFin⟩
theorem classEquiv_187 : FinImplies Eq187 Eq1 ∧ FinImplies Eq1 Eq187 :=
  ⟨atomic_187_1.toFin, atomic_1_187.toFin⟩
theorem classEquiv_188 : FinImplies Eq188 Eq1 ∧ FinImplies Eq1 Eq188 :=
  ⟨atomic_188_1.toFin, atomic_1_188.toFin⟩
theorem classEquiv_189 : FinImplies Eq189 Eq12 ∧ FinImplies Eq12 Eq189 :=
  ⟨atomic_189_12.toFin, atomic_12_189.toFin⟩
theorem classEquiv_190 : FinImplies Eq190 Eq1 ∧ FinImplies Eq1 Eq190 :=
  ⟨atomic_190_1.toFin, atomic_1_190.toFin⟩
theorem classEquiv_191 : FinImplies Eq191 Eq1 ∧ FinImplies Eq1 Eq191 :=
  ⟨atomic_191_1.toFin, atomic_1_191.toFin⟩
theorem classEquiv_192 : FinImplies Eq192 Eq1 ∧ FinImplies Eq1 Eq192 :=
  ⟨atomic_192_1.toFin, atomic_1_192.toFin⟩
theorem classEquiv_193 : FinImplies Eq193 Eq137 ∧ FinImplies Eq137 Eq193 :=
  ⟨atomic_193_137.toFin, atomic_137_193.toFin⟩
theorem classEquiv_194 : FinImplies Eq194 Eq1 ∧ FinImplies Eq1 Eq194 :=
  ⟨atomic_194_1.toFin, atomic_1_194.toFin⟩
theorem classEquiv_195 : FinImplies Eq195 Eq1 ∧ FinImplies Eq1 Eq195 :=
  ⟨atomic_195_1.toFin, atomic_1_195.toFin⟩
theorem classEquiv_196 : FinImplies Eq196 Eq1 ∧ FinImplies Eq1 Eq196 :=
  ⟨atomic_196_1.toFin, atomic_1_196.toFin⟩
theorem classEquiv_197 : FinImplies Eq197 Eq12 ∧ FinImplies Eq12 Eq197 :=
  ⟨atomic_197_12.toFin, atomic_12_197.toFin⟩
theorem classEquiv_198 : FinImplies Eq198 Eq1 ∧ FinImplies Eq1 Eq198 :=
  ⟨atomic_198_1.toFin, atomic_1_198.toFin⟩
theorem classEquiv_199 : FinImplies Eq199 Eq1 ∧ FinImplies Eq1 Eq199 :=
  ⟨atomic_199_1.toFin, atomic_1_199.toFin⟩
theorem classEquiv_200 : FinImplies Eq200 Eq1 ∧ FinImplies Eq1 Eq200 :=
  ⟨atomic_200_1.toFin, atomic_1_200.toFin⟩
theorem classEquiv_201 : FinImplies Eq201 Eq1 ∧ FinImplies Eq1 Eq201 :=
  ⟨atomic_201_1.toFin, atomic_1_201.toFin⟩
theorem classEquiv_202 : FinImplies Eq202 Eq202 ∧ FinImplies Eq202 Eq202 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_203 : FinImplies Eq203 Eq3 ∧ FinImplies Eq3 Eq203 :=
  ⟨atomic_203_3.toFin, atomic_3_203.toFin⟩
theorem classEquiv_204 : FinImplies Eq204 Eq204 ∧ FinImplies Eq204 Eq204 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_205 : FinImplies Eq205 Eq205 ∧ FinImplies Eq205 Eq205 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_206 : FinImplies Eq206 Eq3 ∧ FinImplies Eq3 Eq206 :=
  ⟨atomic_206_3.toFin, atomic_3_206.toFin⟩
theorem classEquiv_207 : FinImplies Eq207 Eq207 ∧ FinImplies Eq207 Eq207 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_208 : FinImplies Eq208 Eq208 ∧ FinImplies Eq208 Eq208 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_209 : FinImplies Eq209 Eq3 ∧ FinImplies Eq3 Eq209 :=
  ⟨atomic_209_3.toFin, atomic_3_209.toFin⟩
theorem classEquiv_210 : FinImplies Eq210 Eq210 ∧ FinImplies Eq210 Eq210 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_211 : FinImplies Eq211 Eq25 ∧ FinImplies Eq25 Eq211 :=
  ⟨atomic_211_25.toFin, atomic_25_211.toFin⟩
theorem classEquiv_212 : FinImplies Eq212 Eq3 ∧ FinImplies Eq3 Eq212 :=
  ⟨atomic_212_3.toFin, atomic_3_212.toFin⟩
theorem classEquiv_213 : FinImplies Eq213 Eq24 ∧ FinImplies Eq24 Eq213 :=
  ⟨atomic_213_24.toFin, atomic_24_213.toFin⟩
theorem classEquiv_214 : FinImplies Eq214 Eq160 ∧ FinImplies Eq160 Eq214 :=
  ⟨atomic_214_160.toFin, atomic_160_214.toFin⟩
theorem classEquiv_215 : FinImplies Eq215 Eq3 ∧ FinImplies Eq3 Eq215 :=
  ⟨atomic_215_3.toFin, atomic_3_215.toFin⟩
theorem classEquiv_216 : FinImplies Eq216 Eq3 ∧ FinImplies Eq3 Eq216 :=
  ⟨atomic_216_3.toFin, atomic_3_216.toFin⟩
theorem classEquiv_217 : FinImplies Eq217 Eq217 ∧ FinImplies Eq217 Eq217 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_218 : FinImplies Eq218 Eq13 ∧ FinImplies Eq13 Eq218 :=
  ⟨atomic_218_13.toFin, atomic_13_218.toFin⟩
theorem classEquiv_219 : FinImplies Eq219 Eq1 ∧ FinImplies Eq1 Eq219 :=
  ⟨atomic_219_1.toFin, atomic_1_219.toFin⟩
theorem classEquiv_220 : FinImplies Eq220 Eq220 ∧ FinImplies Eq220 Eq220 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_221 : FinImplies Eq221 Eq117 ∧ FinImplies Eq117 Eq221 :=
  ⟨atomic_221_117.toFin, atomic_117_221.toFin⟩
theorem classEquiv_222 : FinImplies Eq222 Eq1 ∧ FinImplies Eq1 Eq222 :=
  ⟨atomic_222_1.toFin, atomic_1_222.toFin⟩
theorem classEquiv_223 : FinImplies Eq223 Eq223 ∧ FinImplies Eq223 Eq223 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_224 : FinImplies Eq224 Eq1 ∧ FinImplies Eq1 Eq224 :=
  ⟨atomic_224_1.toFin, atomic_1_224.toFin⟩
theorem classEquiv_225 : FinImplies Eq225 Eq1 ∧ FinImplies Eq1 Eq225 :=
  ⟨atomic_225_1.toFin, atomic_1_225.toFin⟩
theorem classEquiv_226 : FinImplies Eq226 Eq1 ∧ FinImplies Eq1 Eq226 :=
  ⟨atomic_226_1.toFin, atomic_1_226.toFin⟩
theorem classEquiv_227 : FinImplies Eq227 Eq227 ∧ FinImplies Eq227 Eq227 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_228 : FinImplies Eq228 Eq72 ∧ FinImplies Eq72 Eq228 :=
  ⟨atomic_228_72.toFin, atomic_72_228.toFin⟩
theorem classEquiv_229 : FinImplies Eq229 Eq1 ∧ FinImplies Eq1 Eq229 :=
  ⟨atomic_229_1.toFin, atomic_1_229.toFin⟩
theorem classEquiv_230 : FinImplies Eq230 Eq230 ∧ FinImplies Eq230 Eq230 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_231 : FinImplies Eq231 Eq1 ∧ FinImplies Eq1 Eq231 :=
  ⟨atomic_231_1.toFin, atomic_1_231.toFin⟩
theorem classEquiv_232 : FinImplies Eq232 Eq1 ∧ FinImplies Eq1 Eq232 :=
  ⟨atomic_232_1.toFin, atomic_1_232.toFin⟩
theorem classEquiv_233 : FinImplies Eq233 Eq4 ∧ FinImplies Eq4 Eq233 :=
  ⟨atomic_233_4.toFin, atomic_4_233.toFin⟩
theorem classEquiv_234 : FinImplies Eq234 Eq1 ∧ FinImplies Eq1 Eq234 :=
  ⟨atomic_234_1.toFin, atomic_1_234.toFin⟩
theorem classEquiv_235 : FinImplies Eq235 Eq1 ∧ FinImplies Eq1 Eq235 :=
  ⟨atomic_235_1.toFin, atomic_1_235.toFin⟩
theorem classEquiv_236 : FinImplies Eq236 Eq1 ∧ FinImplies Eq1 Eq236 :=
  ⟨atomic_236_1.toFin, atomic_1_236.toFin⟩
theorem classEquiv_237 : FinImplies Eq237 Eq237 ∧ FinImplies Eq237 Eq237 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_238 : FinImplies Eq238 Eq1 ∧ FinImplies Eq1 Eq238 :=
  ⟨atomic_238_1.toFin, atomic_1_238.toFin⟩
theorem classEquiv_239 : FinImplies Eq239 Eq1 ∧ FinImplies Eq1 Eq239 :=
  ⟨atomic_239_1.toFin, atomic_1_239.toFin⟩
theorem classEquiv_240 : FinImplies Eq240 Eq1 ∧ FinImplies Eq1 Eq240 :=
  ⟨atomic_240_1.toFin, atomic_1_240.toFin⟩
theorem classEquiv_241 : FinImplies Eq241 Eq30 ∧ FinImplies Eq30 Eq241 :=
  ⟨atomic_241_30.toFin, atomic_30_241.toFin⟩
theorem classEquiv_242 : FinImplies Eq242 Eq1 ∧ FinImplies Eq1 Eq242 :=
  ⟨atomic_242_1.toFin, atomic_1_242.toFin⟩
theorem classEquiv_243 : FinImplies Eq243 Eq1 ∧ FinImplies Eq1 Eq243 :=
  ⟨atomic_243_1.toFin, atomic_1_243.toFin⟩
theorem classEquiv_244 : FinImplies Eq244 Eq1 ∧ FinImplies Eq1 Eq244 :=
  ⟨atomic_244_1.toFin, atomic_1_244.toFin⟩
theorem classEquiv_245 : FinImplies Eq245 Eq30 ∧ FinImplies Eq30 Eq245 :=
  ⟨atomic_245_30.toFin, atomic_30_245.toFin⟩
theorem classEquiv_246 : FinImplies Eq246 Eq1 ∧ FinImplies Eq1 Eq246 :=
  ⟨atomic_246_1.toFin, atomic_1_246.toFin⟩
theorem classEquiv_247 : FinImplies Eq247 Eq1 ∧ FinImplies Eq1 Eq247 :=
  ⟨atomic_247_1.toFin, atomic_1_247.toFin⟩
theorem classEquiv_248 : FinImplies Eq248 Eq1 ∧ FinImplies Eq1 Eq248 :=
  ⟨atomic_248_1.toFin, atomic_1_248.toFin⟩
theorem classEquiv_249 : FinImplies Eq249 Eq4 ∧ FinImplies Eq4 Eq249 :=
  ⟨atomic_249_4.toFin, atomic_4_249.toFin⟩
theorem classEquiv_250 : FinImplies Eq250 Eq1 ∧ FinImplies Eq1 Eq250 :=
  ⟨atomic_250_1.toFin, atomic_1_250.toFin⟩
theorem classEquiv_251 : FinImplies Eq251 Eq1 ∧ FinImplies Eq1 Eq251 :=
  ⟨atomic_251_1.toFin, atomic_1_251.toFin⟩
theorem classEquiv_252 : FinImplies Eq252 Eq1 ∧ FinImplies Eq1 Eq252 :=
  ⟨atomic_252_1.toFin, atomic_1_252.toFin⟩
theorem classEquiv_253 : FinImplies Eq253 Eq1 ∧ FinImplies Eq1 Eq253 :=
  ⟨atomic_253_1.toFin, atomic_1_253.toFin⟩
theorem classEquiv_254 : FinImplies Eq254 Eq2 ∧ FinImplies Eq2 Eq254 :=
  ⟨atomic_254_2.toFin, atomic_2_254.toFin⟩
theorem classEquiv_255 : FinImplies Eq255 Eq3 ∧ FinImplies Eq3 Eq255 :=
  ⟨atomic_255_3.toFin, atomic_3_255.toFin⟩
theorem classEquiv_256 : FinImplies Eq256 Eq256 ∧ FinImplies Eq256 Eq256 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_257 : FinImplies Eq257 Eq25 ∧ FinImplies Eq25 Eq257 :=
  ⟨atomic_257_25.toFin, atomic_25_257.toFin⟩
theorem classEquiv_258 : FinImplies Eq258 Eq3 ∧ FinImplies Eq3 Eq258 :=
  ⟨atomic_258_3.toFin, atomic_3_258.toFin⟩
theorem classEquiv_259 : FinImplies Eq259 Eq259 ∧ FinImplies Eq259 Eq259 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_260 : FinImplies Eq260 Eq208 ∧ FinImplies Eq208 Eq260 :=
  ⟨atomic_260_208.toFin, atomic_208_260.toFin⟩
theorem classEquiv_261 : FinImplies Eq261 Eq3 ∧ FinImplies Eq3 Eq261 :=
  ⟨atomic_261_3.toFin, atomic_3_261.toFin⟩
theorem classEquiv_262 : FinImplies Eq262 Eq262 ∧ FinImplies Eq262 Eq262 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_263 : FinImplies Eq263 Eq263 ∧ FinImplies Eq263 Eq263 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_264 : FinImplies Eq264 Eq3 ∧ FinImplies Eq3 Eq264 :=
  ⟨atomic_264_3.toFin, atomic_3_264.toFin⟩
theorem classEquiv_265 : FinImplies Eq265 Eq265 ∧ FinImplies Eq265 Eq265 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_266 : FinImplies Eq266 Eq3 ∧ FinImplies Eq3 Eq266 :=
  ⟨atomic_266_3.toFin, atomic_3_266.toFin⟩
theorem classEquiv_267 : FinImplies Eq267 Eq3 ∧ FinImplies Eq3 Eq267 :=
  ⟨atomic_267_3.toFin, atomic_3_267.toFin⟩
theorem classEquiv_268 : FinImplies Eq268 Eq3 ∧ FinImplies Eq3 Eq268 :=
  ⟨atomic_268_3.toFin, atomic_3_268.toFin⟩
theorem classEquiv_269 : FinImplies Eq269 Eq269 ∧ FinImplies Eq269 Eq269 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_270 : FinImplies Eq270 Eq270 ∧ FinImplies Eq270 Eq270 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_271 : FinImplies Eq271 Eq1 ∧ FinImplies Eq1 Eq271 :=
  ⟨atomic_271_1.toFin, atomic_1_271.toFin⟩
theorem classEquiv_272 : FinImplies Eq272 Eq272 ∧ FinImplies Eq272 Eq272 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_273 : FinImplies Eq273 Eq117 ∧ FinImplies Eq117 Eq273 :=
  ⟨atomic_273_117.toFin, atomic_117_273.toFin⟩
theorem classEquiv_274 : FinImplies Eq274 Eq1 ∧ FinImplies Eq1 Eq274 :=
  ⟨atomic_274_1.toFin, atomic_1_274.toFin⟩
theorem classEquiv_275 : FinImplies Eq275 Eq4 ∧ FinImplies Eq4 Eq275 :=
  ⟨atomic_275_4.toFin, atomic_4_275.toFin⟩
theorem classEquiv_276 : FinImplies Eq276 Eq1 ∧ FinImplies Eq1 Eq276 :=
  ⟨atomic_276_1.toFin, atomic_1_276.toFin⟩
theorem classEquiv_277 : FinImplies Eq277 Eq1 ∧ FinImplies Eq1 Eq277 :=
  ⟨atomic_277_1.toFin, atomic_1_277.toFin⟩
theorem classEquiv_278 : FinImplies Eq278 Eq1 ∧ FinImplies Eq1 Eq278 :=
  ⟨atomic_278_1.toFin, atomic_1_278.toFin⟩
theorem classEquiv_279 : FinImplies Eq279 Eq27 ∧ FinImplies Eq27 Eq279 :=
  ⟨atomic_279_27.toFin, atomic_27_279.toFin⟩
theorem classEquiv_280 : FinImplies Eq280 Eq13 ∧ FinImplies Eq13 Eq280 :=
  ⟨atomic_280_13.toFin, atomic_13_280.toFin⟩
theorem classEquiv_281 : FinImplies Eq281 Eq1 ∧ FinImplies Eq1 Eq281 :=
  ⟨atomic_281_1.toFin, atomic_1_281.toFin⟩
theorem classEquiv_282 : FinImplies Eq282 Eq4 ∧ FinImplies Eq4 Eq282 :=
  ⟨atomic_282_4.toFin, atomic_4_282.toFin⟩
theorem classEquiv_283 : FinImplies Eq283 Eq1 ∧ FinImplies Eq1 Eq283 :=
  ⟨atomic_283_1.toFin, atomic_1_283.toFin⟩
theorem classEquiv_284 : FinImplies Eq284 Eq1 ∧ FinImplies Eq1 Eq284 :=
  ⟨atomic_284_1.toFin, atomic_1_284.toFin⟩
theorem classEquiv_285 : FinImplies Eq285 Eq4 ∧ FinImplies Eq4 Eq285 :=
  ⟨atomic_285_4.toFin, atomic_4_285.toFin⟩
theorem classEquiv_286 : FinImplies Eq286 Eq1 ∧ FinImplies Eq1 Eq286 :=
  ⟨atomic_286_1.toFin, atomic_1_286.toFin⟩
theorem classEquiv_287 : FinImplies Eq287 Eq1 ∧ FinImplies Eq1 Eq287 :=
  ⟨atomic_287_1.toFin, atomic_1_287.toFin⟩
theorem classEquiv_288 : FinImplies Eq288 Eq1 ∧ FinImplies Eq1 Eq288 :=
  ⟨atomic_288_1.toFin, atomic_1_288.toFin⟩
theorem classEquiv_289 : FinImplies Eq289 Eq27 ∧ FinImplies Eq27 Eq289 :=
  ⟨atomic_289_27.toFin, atomic_27_289.toFin⟩
theorem classEquiv_290 : FinImplies Eq290 Eq1 ∧ FinImplies Eq1 Eq290 :=
  ⟨atomic_290_1.toFin, atomic_1_290.toFin⟩
theorem classEquiv_291 : FinImplies Eq291 Eq1 ∧ FinImplies Eq1 Eq291 :=
  ⟨atomic_291_1.toFin, atomic_1_291.toFin⟩
theorem classEquiv_292 : FinImplies Eq292 Eq1 ∧ FinImplies Eq1 Eq292 :=
  ⟨atomic_292_1.toFin, atomic_1_292.toFin⟩
theorem classEquiv_293 : FinImplies Eq293 Eq4 ∧ FinImplies Eq4 Eq293 :=
  ⟨atomic_293_4.toFin, atomic_4_293.toFin⟩
theorem classEquiv_294 : FinImplies Eq294 Eq1 ∧ FinImplies Eq1 Eq294 :=
  ⟨atomic_294_1.toFin, atomic_1_294.toFin⟩
theorem classEquiv_295 : FinImplies Eq295 Eq1 ∧ FinImplies Eq1 Eq295 :=
  ⟨atomic_295_1.toFin, atomic_1_295.toFin⟩
theorem classEquiv_296 : FinImplies Eq296 Eq1 ∧ FinImplies Eq1 Eq296 :=
  ⟨atomic_296_1.toFin, atomic_1_296.toFin⟩
theorem classEquiv_297 : FinImplies Eq297 Eq4 ∧ FinImplies Eq4 Eq297 :=
  ⟨atomic_297_4.toFin, atomic_4_297.toFin⟩
theorem classEquiv_298 : FinImplies Eq298 Eq1 ∧ FinImplies Eq1 Eq298 :=
  ⟨atomic_298_1.toFin, atomic_1_298.toFin⟩
theorem classEquiv_299 : FinImplies Eq299 Eq1 ∧ FinImplies Eq1 Eq299 :=
  ⟨atomic_299_1.toFin, atomic_1_299.toFin⟩
theorem classEquiv_300 : FinImplies Eq300 Eq1 ∧ FinImplies Eq1 Eq300 :=
  ⟨atomic_300_1.toFin, atomic_1_300.toFin⟩
theorem classEquiv_301 : FinImplies Eq301 Eq4 ∧ FinImplies Eq4 Eq301 :=
  ⟨atomic_301_4.toFin, atomic_4_301.toFin⟩
theorem classEquiv_302 : FinImplies Eq302 Eq1 ∧ FinImplies Eq1 Eq302 :=
  ⟨atomic_302_1.toFin, atomic_1_302.toFin⟩
theorem classEquiv_303 : FinImplies Eq303 Eq1 ∧ FinImplies Eq1 Eq303 :=
  ⟨atomic_303_1.toFin, atomic_1_303.toFin⟩
theorem classEquiv_304 : FinImplies Eq304 Eq1 ∧ FinImplies Eq1 Eq304 :=
  ⟨atomic_304_1.toFin, atomic_1_304.toFin⟩
theorem classEquiv_305 : FinImplies Eq305 Eq1 ∧ FinImplies Eq1 Eq305 :=
  ⟨atomic_305_1.toFin, atomic_1_305.toFin⟩
theorem classEquiv_306 : FinImplies Eq306 Eq306 ∧ FinImplies Eq306 Eq306 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_307 : FinImplies Eq307 Eq307 ∧ FinImplies Eq307 Eq307 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_308 : FinImplies Eq308 Eq308 ∧ FinImplies Eq308 Eq308 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_309 : FinImplies Eq309 Eq309 ∧ FinImplies Eq309 Eq309 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_310 : FinImplies Eq310 Eq310 ∧ FinImplies Eq310 Eq310 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_311 : FinImplies Eq311 Eq311 ∧ FinImplies Eq311 Eq311 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_312 : FinImplies Eq312 Eq312 ∧ FinImplies Eq312 Eq312 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_313 : FinImplies Eq313 Eq313 ∧ FinImplies Eq313 Eq313 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_314 : FinImplies Eq314 Eq314 ∧ FinImplies Eq314 Eq314 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_315 : FinImplies Eq315 Eq39 ∧ FinImplies Eq39 Eq315 :=
  ⟨atomic_315_39.toFin, atomic_39_315.toFin⟩
theorem classEquiv_316 : FinImplies Eq316 Eq313 ∧ FinImplies Eq313 Eq316 :=
  ⟨atomicFin_316_313, atomic_313_316.toFin⟩
theorem classEquiv_317 : FinImplies Eq317 Eq317 ∧ FinImplies Eq317 Eq317 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_318 : FinImplies Eq318 Eq39 ∧ FinImplies Eq39 Eq318 :=
  ⟨atomic_318_39.toFin, atomic_39_318.toFin⟩
theorem classEquiv_319 : FinImplies Eq319 Eq39 ∧ FinImplies Eq39 Eq319 :=
  ⟨atomic_319_39.toFin, atomic_39_319.toFin⟩
theorem classEquiv_320 : FinImplies Eq320 Eq313 ∧ FinImplies Eq313 Eq320 :=
  ⟨atomic_320_313.toFin, atomic_313_320.toFin⟩
theorem classEquiv_321 : FinImplies Eq321 Eq37 ∧ FinImplies Eq37 Eq321 :=
  ⟨atomic_321_37.toFin, atomic_37_321.toFin⟩
theorem classEquiv_322 : FinImplies Eq322 Eq322 ∧ FinImplies Eq322 Eq322 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_323 : FinImplies Eq323 Eq37 ∧ FinImplies Eq37 Eq323 :=
  ⟨atomic_323_37.toFin, atomic_37_323.toFin⟩
theorem classEquiv_324 : FinImplies Eq324 Eq324 ∧ FinImplies Eq324 Eq324 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_325 : FinImplies Eq325 Eq325 ∧ FinImplies Eq325 Eq325 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_326 : FinImplies Eq326 Eq326 ∧ FinImplies Eq326 Eq326 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_327 : FinImplies Eq327 Eq37 ∧ FinImplies Eq37 Eq327 :=
  ⟨atomic_327_37.toFin, atomic_37_327.toFin⟩
theorem classEquiv_328 : FinImplies Eq328 Eq328 ∧ FinImplies Eq328 Eq328 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_329 : FinImplies Eq329 Eq37 ∧ FinImplies Eq37 Eq329 :=
  ⟨atomic_329_37.toFin, atomic_37_329.toFin⟩
theorem classEquiv_330 : FinImplies Eq330 Eq37 ∧ FinImplies Eq37 Eq330 :=
  ⟨atomic_330_37.toFin, atomic_37_330.toFin⟩
theorem classEquiv_331 : FinImplies Eq331 Eq331 ∧ FinImplies Eq331 Eq331 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_332 : FinImplies Eq332 Eq332 ∧ FinImplies Eq332 Eq332 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_333 : FinImplies Eq333 Eq40 ∧ FinImplies Eq40 Eq333 :=
  ⟨atomic_333_40.toFin, atomic_40_333.toFin⟩
theorem classEquiv_334 : FinImplies Eq334 Eq334 ∧ FinImplies Eq334 Eq334 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_335 : FinImplies Eq335 Eq335 ∧ FinImplies Eq335 Eq335 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_336 : FinImplies Eq336 Eq40 ∧ FinImplies Eq40 Eq336 :=
  ⟨atomic_336_40.toFin, atomic_40_336.toFin⟩
theorem classEquiv_337 : FinImplies Eq337 Eq40 ∧ FinImplies Eq40 Eq337 :=
  ⟨atomic_337_40.toFin, atomic_40_337.toFin⟩
theorem classEquiv_338 : FinImplies Eq338 Eq335 ∧ FinImplies Eq335 Eq338 :=
  ⟨atomic_338_335.toFin, atomic_335_338.toFin⟩
theorem classEquiv_339 : FinImplies Eq339 Eq40 ∧ FinImplies Eq40 Eq339 :=
  ⟨atomic_339_40.toFin, atomic_40_339.toFin⟩
theorem classEquiv_340 : FinImplies Eq340 Eq40 ∧ FinImplies Eq40 Eq340 :=
  ⟨atomic_340_40.toFin, atomic_40_340.toFin⟩
theorem classEquiv_341 : FinImplies Eq341 Eq40 ∧ FinImplies Eq40 Eq341 :=
  ⟨atomic_341_40.toFin, atomic_40_341.toFin⟩
theorem classEquiv_342 : FinImplies Eq342 Eq335 ∧ FinImplies Eq335 Eq342 :=
  ⟨atomic_342_335.toFin, atomic_335_342.toFin⟩
theorem classEquiv_343 : FinImplies Eq343 Eq40 ∧ FinImplies Eq40 Eq343 :=
  ⟨atomic_343_40.toFin, atomic_40_343.toFin⟩
theorem classEquiv_344 : FinImplies Eq344 Eq40 ∧ FinImplies Eq40 Eq344 :=
  ⟨atomic_344_40.toFin, atomic_40_344.toFin⟩
theorem classEquiv_345 : FinImplies Eq345 Eq40 ∧ FinImplies Eq40 Eq345 :=
  ⟨atomic_345_40.toFin, atomic_40_345.toFin⟩
theorem classEquiv_346 : FinImplies Eq346 Eq335 ∧ FinImplies Eq335 Eq346 :=
  ⟨atomic_346_335.toFin, atomic_335_346.toFin⟩
theorem classEquiv_347 : FinImplies Eq347 Eq40 ∧ FinImplies Eq40 Eq347 :=
  ⟨atomic_347_40.toFin, atomic_40_347.toFin⟩
theorem classEquiv_348 : FinImplies Eq348 Eq40 ∧ FinImplies Eq40 Eq348 :=
  ⟨atomic_348_40.toFin, atomic_40_348.toFin⟩
theorem classEquiv_349 : FinImplies Eq349 Eq40 ∧ FinImplies Eq40 Eq349 :=
  ⟨atomic_349_40.toFin, atomic_40_349.toFin⟩
theorem classEquiv_350 : FinImplies Eq350 Eq335 ∧ FinImplies Eq335 Eq350 :=
  ⟨atomic_350_335.toFin, atomic_335_350.toFin⟩
theorem classEquiv_351 : FinImplies Eq351 Eq40 ∧ FinImplies Eq40 Eq351 :=
  ⟨atomic_351_40.toFin, atomic_40_351.toFin⟩
theorem classEquiv_352 : FinImplies Eq352 Eq40 ∧ FinImplies Eq40 Eq352 :=
  ⟨atomic_352_40.toFin, atomic_40_352.toFin⟩
theorem classEquiv_353 : FinImplies Eq353 Eq40 ∧ FinImplies Eq40 Eq353 :=
  ⟨atomic_353_40.toFin, atomic_40_353.toFin⟩
theorem classEquiv_354 : FinImplies Eq354 Eq335 ∧ FinImplies Eq335 Eq354 :=
  ⟨atomic_354_335.toFin, atomic_335_354.toFin⟩
theorem classEquiv_355 : FinImplies Eq355 Eq40 ∧ FinImplies Eq40 Eq355 :=
  ⟨atomic_355_40.toFin, atomic_40_355.toFin⟩
theorem classEquiv_356 : FinImplies Eq356 Eq40 ∧ FinImplies Eq40 Eq356 :=
  ⟨atomic_356_40.toFin, atomic_40_356.toFin⟩
theorem classEquiv_357 : FinImplies Eq357 Eq40 ∧ FinImplies Eq40 Eq357 :=
  ⟨atomic_357_40.toFin, atomic_40_357.toFin⟩
theorem classEquiv_358 : FinImplies Eq358 Eq358 ∧ FinImplies Eq358 Eq358 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_359 : FinImplies Eq359 Eq359 ∧ FinImplies Eq359 Eq359 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_360 : FinImplies Eq360 Eq360 ∧ FinImplies Eq360 Eq360 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_361 : FinImplies Eq361 Eq361 ∧ FinImplies Eq361 Eq361 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_362 : FinImplies Eq362 Eq362 ∧ FinImplies Eq362 Eq362 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_363 : FinImplies Eq363 Eq363 ∧ FinImplies Eq363 Eq363 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_364 : FinImplies Eq364 Eq364 ∧ FinImplies Eq364 Eq364 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_365 : FinImplies Eq365 Eq365 ∧ FinImplies Eq365 Eq365 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_366 : FinImplies Eq366 Eq366 ∧ FinImplies Eq366 Eq366 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_367 : FinImplies Eq367 Eq367 ∧ FinImplies Eq367 Eq367 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_368 : FinImplies Eq368 Eq367 ∧ FinImplies Eq367 Eq368 :=
  ⟨atomic_368_367.toFin, atomic_367_368.toFin⟩
theorem classEquiv_369 : FinImplies Eq369 Eq369 ∧ FinImplies Eq369 Eq369 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_370 : FinImplies Eq370 Eq370 ∧ FinImplies Eq370 Eq370 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_371 : FinImplies Eq371 Eq371 ∧ FinImplies Eq371 Eq371 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_372 : FinImplies Eq372 Eq365 ∧ FinImplies Eq365 Eq372 :=
  ⟨atomic_372_365.toFin, atomic_365_372.toFin⟩
theorem classEquiv_373 : FinImplies Eq373 Eq37 ∧ FinImplies Eq37 Eq373 :=
  ⟨atomic_373_37.toFin, atomic_37_373.toFin⟩
theorem classEquiv_374 : FinImplies Eq374 Eq374 ∧ FinImplies Eq374 Eq374 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_375 : FinImplies Eq375 Eq37 ∧ FinImplies Eq37 Eq375 :=
  ⟨atomic_375_37.toFin, atomic_37_375.toFin⟩
theorem classEquiv_376 : FinImplies Eq376 Eq324 ∧ FinImplies Eq324 Eq376 :=
  ⟨atomic_376_324.toFin, atomic_324_376.toFin⟩
theorem classEquiv_377 : FinImplies Eq377 Eq377 ∧ FinImplies Eq377 Eq377 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_378 : FinImplies Eq378 Eq378 ∧ FinImplies Eq378 Eq378 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_379 : FinImplies Eq379 Eq37 ∧ FinImplies Eq37 Eq379 :=
  ⟨atomic_379_37.toFin, atomic_37_379.toFin⟩
theorem classEquiv_380 : FinImplies Eq380 Eq380 ∧ FinImplies Eq380 Eq380 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_381 : FinImplies Eq381 Eq37 ∧ FinImplies Eq37 Eq381 :=
  ⟨atomic_381_37.toFin, atomic_37_381.toFin⟩
theorem classEquiv_382 : FinImplies Eq382 Eq37 ∧ FinImplies Eq37 Eq382 :=
  ⟨atomic_382_37.toFin, atomic_37_382.toFin⟩
theorem classEquiv_383 : FinImplies Eq383 Eq383 ∧ FinImplies Eq383 Eq383 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_384 : FinImplies Eq384 Eq384 ∧ FinImplies Eq384 Eq384 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_385 : FinImplies Eq385 Eq40 ∧ FinImplies Eq40 Eq385 :=
  ⟨atomic_385_40.toFin, atomic_40_385.toFin⟩
theorem classEquiv_386 : FinImplies Eq386 Eq331 ∧ FinImplies Eq331 Eq386 :=
  ⟨atomic_386_331.toFin, atomic_331_386.toFin⟩
theorem classEquiv_387 : FinImplies Eq387 Eq38 ∧ FinImplies Eq38 Eq387 :=
  ⟨atomic_387_38.toFin, atomic_38_387.toFin⟩
theorem classEquiv_388 : FinImplies Eq388 Eq40 ∧ FinImplies Eq40 Eq388 :=
  ⟨atomic_388_40.toFin, atomic_40_388.toFin⟩
theorem classEquiv_389 : FinImplies Eq389 Eq40 ∧ FinImplies Eq40 Eq389 :=
  ⟨atomic_389_40.toFin, atomic_40_389.toFin⟩
theorem classEquiv_390 : FinImplies Eq390 Eq38 ∧ FinImplies Eq38 Eq390 :=
  ⟨atomic_390_38.toFin, atomic_38_390.toFin⟩
theorem classEquiv_391 : FinImplies Eq391 Eq40 ∧ FinImplies Eq40 Eq391 :=
  ⟨atomic_391_40.toFin, atomic_40_391.toFin⟩
theorem classEquiv_392 : FinImplies Eq392 Eq40 ∧ FinImplies Eq40 Eq392 :=
  ⟨atomic_392_40.toFin, atomic_40_392.toFin⟩
theorem classEquiv_393 : FinImplies Eq393 Eq40 ∧ FinImplies Eq40 Eq393 :=
  ⟨atomic_393_40.toFin, atomic_40_393.toFin⟩
theorem classEquiv_394 : FinImplies Eq394 Eq394 ∧ FinImplies Eq394 Eq394 :=
  ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩
theorem classEquiv_395 : FinImplies Eq395 Eq40 ∧ FinImplies Eq40 Eq395 :=
  ⟨atomic_395_40.toFin, atomic_40_395.toFin⟩
theorem classEquiv_396 : FinImplies Eq396 Eq40 ∧ FinImplies Eq40 Eq396 :=
  ⟨atomic_396_40.toFin, atomic_40_396.toFin⟩
theorem classEquiv_397 : FinImplies Eq397 Eq40 ∧ FinImplies Eq40 Eq397 :=
  ⟨atomic_397_40.toFin, atomic_40_397.toFin⟩
theorem classEquiv_398 : FinImplies Eq398 Eq38 ∧ FinImplies Eq38 Eq398 :=
  ⟨atomic_398_38.toFin, atomic_38_398.toFin⟩
theorem classEquiv_399 : FinImplies Eq399 Eq40 ∧ FinImplies Eq40 Eq399 :=
  ⟨atomic_399_40.toFin, atomic_40_399.toFin⟩
theorem classEquiv_400 : FinImplies Eq400 Eq40 ∧ FinImplies Eq40 Eq400 :=
  ⟨atomic_400_40.toFin, atomic_40_400.toFin⟩
theorem classEquiv_401 : FinImplies Eq401 Eq40 ∧ FinImplies Eq40 Eq401 :=
  ⟨atomic_401_40.toFin, atomic_40_401.toFin⟩
theorem classEquiv_402 : FinImplies Eq402 Eq38 ∧ FinImplies Eq38 Eq402 :=
  ⟨atomic_402_38.toFin, atomic_38_402.toFin⟩
theorem classEquiv_403 : FinImplies Eq403 Eq40 ∧ FinImplies Eq40 Eq403 :=
  ⟨atomic_403_40.toFin, atomic_40_403.toFin⟩
theorem classEquiv_404 : FinImplies Eq404 Eq40 ∧ FinImplies Eq40 Eq404 :=
  ⟨atomic_404_40.toFin, atomic_40_404.toFin⟩
theorem classEquiv_405 : FinImplies Eq405 Eq40 ∧ FinImplies Eq40 Eq405 :=
  ⟨atomic_405_40.toFin, atomic_40_405.toFin⟩
theorem classEquiv_406 : FinImplies Eq406 Eq38 ∧ FinImplies Eq38 Eq406 :=
  ⟨atomic_406_38.toFin, atomic_38_406.toFin⟩
theorem classEquiv_407 : FinImplies Eq407 Eq40 ∧ FinImplies Eq40 Eq407 :=
  ⟨atomic_407_40.toFin, atomic_40_407.toFin⟩
theorem classEquiv_408 : FinImplies Eq408 Eq40 ∧ FinImplies Eq40 Eq408 :=
  ⟨atomic_408_40.toFin, atomic_40_408.toFin⟩
theorem classEquiv_409 : FinImplies Eq409 Eq40 ∧ FinImplies Eq40 Eq409 :=
  ⟨atomic_409_40.toFin, atomic_40_409.toFin⟩

/-- Indexed class-collapse theorem for all `i : Fin 410`. -/
theorem eqAt_finEquiv_rep (i : Fin 410) :
    FinImplies (EqAt i) (EqAt (repOf (classOf i))) ∧
    FinImplies (EqAt (repOf (classOf i))) (EqAt i) := by
  have hlo0 : 0 ≤ i.val := Nat.zero_le _
  have hhi0 : i.val < 410 := i.isLt
  if h_0_205 : i.val < 205 then
    if h_0_102 : i.val < 102 then
      if h_0_51 : i.val < 51 then
        if h_0_25 : i.val < 25 then
          if h_0_12 : i.val < 12 then
            if h_0_6 : i.val < 6 then
              if h_0_3 : i.val < 3 then
                if h_0_1 : i.val < 1 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_1) hlo0) : i = ⟨0, by decide⟩)]; exact classEquiv_0
                else
                  have h_0_1ge : 1 ≤ i.val := Nat.le_of_not_lt h_0_1
                  if h_1_2 : i.val < 2 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_1_2) h_0_1ge) : i = ⟨1, by decide⟩)]; exact classEquiv_1
                  else
                    have h_1_2ge : 2 ≤ i.val := Nat.le_of_not_lt h_1_2
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_3) h_1_2ge) : i = ⟨2, by decide⟩)]; exact classEquiv_2
              else
                have h_0_3ge : 3 ≤ i.val := Nat.le_of_not_lt h_0_3
                if h_3_4 : i.val < 4 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_3_4) h_0_3ge) : i = ⟨3, by decide⟩)]; exact classEquiv_3
                else
                  have h_3_4ge : 4 ≤ i.val := Nat.le_of_not_lt h_3_4
                  if h_4_5 : i.val < 5 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_4_5) h_3_4ge) : i = ⟨4, by decide⟩)]; exact classEquiv_4
                  else
                    have h_4_5ge : 5 ≤ i.val := Nat.le_of_not_lt h_4_5
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_6) h_4_5ge) : i = ⟨5, by decide⟩)]; exact classEquiv_5
            else
              have h_0_6ge : 6 ≤ i.val := Nat.le_of_not_lt h_0_6
              if h_6_9 : i.val < 9 then
                if h_6_7 : i.val < 7 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_7) h_0_6ge) : i = ⟨6, by decide⟩)]; exact classEquiv_6
                else
                  have h_6_7ge : 7 ≤ i.val := Nat.le_of_not_lt h_6_7
                  if h_7_8 : i.val < 8 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_7_8) h_6_7ge) : i = ⟨7, by decide⟩)]; exact classEquiv_7
                  else
                    have h_7_8ge : 8 ≤ i.val := Nat.le_of_not_lt h_7_8
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_6_9) h_7_8ge) : i = ⟨8, by decide⟩)]; exact classEquiv_8
              else
                have h_6_9ge : 9 ≤ i.val := Nat.le_of_not_lt h_6_9
                if h_9_10 : i.val < 10 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_9_10) h_6_9ge) : i = ⟨9, by decide⟩)]; exact classEquiv_9
                else
                  have h_9_10ge : 10 ≤ i.val := Nat.le_of_not_lt h_9_10
                  if h_10_11 : i.val < 11 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_10_11) h_9_10ge) : i = ⟨10, by decide⟩)]; exact classEquiv_10
                  else
                    have h_10_11ge : 11 ≤ i.val := Nat.le_of_not_lt h_10_11
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_12) h_10_11ge) : i = ⟨11, by decide⟩)]; exact classEquiv_11
          else
            have h_0_12ge : 12 ≤ i.val := Nat.le_of_not_lt h_0_12
            if h_12_18 : i.val < 18 then
              if h_12_15 : i.val < 15 then
                if h_12_13 : i.val < 13 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_12_13) h_0_12ge) : i = ⟨12, by decide⟩)]; exact classEquiv_12
                else
                  have h_12_13ge : 13 ≤ i.val := Nat.le_of_not_lt h_12_13
                  if h_13_14 : i.val < 14 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_13_14) h_12_13ge) : i = ⟨13, by decide⟩)]; exact classEquiv_13
                  else
                    have h_13_14ge : 14 ≤ i.val := Nat.le_of_not_lt h_13_14
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_12_15) h_13_14ge) : i = ⟨14, by decide⟩)]; exact classEquiv_14
              else
                have h_12_15ge : 15 ≤ i.val := Nat.le_of_not_lt h_12_15
                if h_15_16 : i.val < 16 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_15_16) h_12_15ge) : i = ⟨15, by decide⟩)]; exact classEquiv_15
                else
                  have h_15_16ge : 16 ≤ i.val := Nat.le_of_not_lt h_15_16
                  if h_16_17 : i.val < 17 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_16_17) h_15_16ge) : i = ⟨16, by decide⟩)]; exact classEquiv_16
                  else
                    have h_16_17ge : 17 ≤ i.val := Nat.le_of_not_lt h_16_17
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_12_18) h_16_17ge) : i = ⟨17, by decide⟩)]; exact classEquiv_17
            else
              have h_12_18ge : 18 ≤ i.val := Nat.le_of_not_lt h_12_18
              if h_18_21 : i.val < 21 then
                if h_18_19 : i.val < 19 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_18_19) h_12_18ge) : i = ⟨18, by decide⟩)]; exact classEquiv_18
                else
                  have h_18_19ge : 19 ≤ i.val := Nat.le_of_not_lt h_18_19
                  if h_19_20 : i.val < 20 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_19_20) h_18_19ge) : i = ⟨19, by decide⟩)]; exact classEquiv_19
                  else
                    have h_19_20ge : 20 ≤ i.val := Nat.le_of_not_lt h_19_20
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_18_21) h_19_20ge) : i = ⟨20, by decide⟩)]; exact classEquiv_20
              else
                have h_18_21ge : 21 ≤ i.val := Nat.le_of_not_lt h_18_21
                if h_21_23 : i.val < 23 then
                  if h_21_22 : i.val < 22 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_21_22) h_18_21ge) : i = ⟨21, by decide⟩)]; exact classEquiv_21
                  else
                    have h_21_22ge : 22 ≤ i.val := Nat.le_of_not_lt h_21_22
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_21_23) h_21_22ge) : i = ⟨22, by decide⟩)]; exact classEquiv_22
                else
                  have h_21_23ge : 23 ≤ i.val := Nat.le_of_not_lt h_21_23
                  if h_23_24 : i.val < 24 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_23_24) h_21_23ge) : i = ⟨23, by decide⟩)]; exact classEquiv_23
                  else
                    have h_23_24ge : 24 ≤ i.val := Nat.le_of_not_lt h_23_24
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_25) h_23_24ge) : i = ⟨24, by decide⟩)]; exact classEquiv_24
        else
          have h_0_25ge : 25 ≤ i.val := Nat.le_of_not_lt h_0_25
          if h_25_38 : i.val < 38 then
            if h_25_31 : i.val < 31 then
              if h_25_28 : i.val < 28 then
                if h_25_26 : i.val < 26 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_25_26) h_0_25ge) : i = ⟨25, by decide⟩)]; exact classEquiv_25
                else
                  have h_25_26ge : 26 ≤ i.val := Nat.le_of_not_lt h_25_26
                  if h_26_27 : i.val < 27 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_26_27) h_25_26ge) : i = ⟨26, by decide⟩)]; exact classEquiv_26
                  else
                    have h_26_27ge : 27 ≤ i.val := Nat.le_of_not_lt h_26_27
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_25_28) h_26_27ge) : i = ⟨27, by decide⟩)]; exact classEquiv_27
              else
                have h_25_28ge : 28 ≤ i.val := Nat.le_of_not_lt h_25_28
                if h_28_29 : i.val < 29 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_28_29) h_25_28ge) : i = ⟨28, by decide⟩)]; exact classEquiv_28
                else
                  have h_28_29ge : 29 ≤ i.val := Nat.le_of_not_lt h_28_29
                  if h_29_30 : i.val < 30 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_29_30) h_28_29ge) : i = ⟨29, by decide⟩)]; exact classEquiv_29
                  else
                    have h_29_30ge : 30 ≤ i.val := Nat.le_of_not_lt h_29_30
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_25_31) h_29_30ge) : i = ⟨30, by decide⟩)]; exact classEquiv_30
            else
              have h_25_31ge : 31 ≤ i.val := Nat.le_of_not_lt h_25_31
              if h_31_34 : i.val < 34 then
                if h_31_32 : i.val < 32 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_31_32) h_25_31ge) : i = ⟨31, by decide⟩)]; exact classEquiv_31
                else
                  have h_31_32ge : 32 ≤ i.val := Nat.le_of_not_lt h_31_32
                  if h_32_33 : i.val < 33 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_32_33) h_31_32ge) : i = ⟨32, by decide⟩)]; exact classEquiv_32
                  else
                    have h_32_33ge : 33 ≤ i.val := Nat.le_of_not_lt h_32_33
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_31_34) h_32_33ge) : i = ⟨33, by decide⟩)]; exact classEquiv_33
              else
                have h_31_34ge : 34 ≤ i.val := Nat.le_of_not_lt h_31_34
                if h_34_36 : i.val < 36 then
                  if h_34_35 : i.val < 35 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_34_35) h_31_34ge) : i = ⟨34, by decide⟩)]; exact classEquiv_34
                  else
                    have h_34_35ge : 35 ≤ i.val := Nat.le_of_not_lt h_34_35
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_34_36) h_34_35ge) : i = ⟨35, by decide⟩)]; exact classEquiv_35
                else
                  have h_34_36ge : 36 ≤ i.val := Nat.le_of_not_lt h_34_36
                  if h_36_37 : i.val < 37 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_36_37) h_34_36ge) : i = ⟨36, by decide⟩)]; exact classEquiv_36
                  else
                    have h_36_37ge : 37 ≤ i.val := Nat.le_of_not_lt h_36_37
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_25_38) h_36_37ge) : i = ⟨37, by decide⟩)]; exact classEquiv_37
          else
            have h_25_38ge : 38 ≤ i.val := Nat.le_of_not_lt h_25_38
            if h_38_44 : i.val < 44 then
              if h_38_41 : i.val < 41 then
                if h_38_39 : i.val < 39 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_38_39) h_25_38ge) : i = ⟨38, by decide⟩)]; exact classEquiv_38
                else
                  have h_38_39ge : 39 ≤ i.val := Nat.le_of_not_lt h_38_39
                  if h_39_40 : i.val < 40 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_39_40) h_38_39ge) : i = ⟨39, by decide⟩)]; exact classEquiv_39
                  else
                    have h_39_40ge : 40 ≤ i.val := Nat.le_of_not_lt h_39_40
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_38_41) h_39_40ge) : i = ⟨40, by decide⟩)]; exact classEquiv_40
              else
                have h_38_41ge : 41 ≤ i.val := Nat.le_of_not_lt h_38_41
                if h_41_42 : i.val < 42 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_41_42) h_38_41ge) : i = ⟨41, by decide⟩)]; exact classEquiv_41
                else
                  have h_41_42ge : 42 ≤ i.val := Nat.le_of_not_lt h_41_42
                  if h_42_43 : i.val < 43 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_42_43) h_41_42ge) : i = ⟨42, by decide⟩)]; exact classEquiv_42
                  else
                    have h_42_43ge : 43 ≤ i.val := Nat.le_of_not_lt h_42_43
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_38_44) h_42_43ge) : i = ⟨43, by decide⟩)]; exact classEquiv_43
            else
              have h_38_44ge : 44 ≤ i.val := Nat.le_of_not_lt h_38_44
              if h_44_47 : i.val < 47 then
                if h_44_45 : i.val < 45 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_44_45) h_38_44ge) : i = ⟨44, by decide⟩)]; exact classEquiv_44
                else
                  have h_44_45ge : 45 ≤ i.val := Nat.le_of_not_lt h_44_45
                  if h_45_46 : i.val < 46 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_45_46) h_44_45ge) : i = ⟨45, by decide⟩)]; exact classEquiv_45
                  else
                    have h_45_46ge : 46 ≤ i.val := Nat.le_of_not_lt h_45_46
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_44_47) h_45_46ge) : i = ⟨46, by decide⟩)]; exact classEquiv_46
              else
                have h_44_47ge : 47 ≤ i.val := Nat.le_of_not_lt h_44_47
                if h_47_49 : i.val < 49 then
                  if h_47_48 : i.val < 48 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_47_48) h_44_47ge) : i = ⟨47, by decide⟩)]; exact classEquiv_47
                  else
                    have h_47_48ge : 48 ≤ i.val := Nat.le_of_not_lt h_47_48
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_47_49) h_47_48ge) : i = ⟨48, by decide⟩)]; exact classEquiv_48
                else
                  have h_47_49ge : 49 ≤ i.val := Nat.le_of_not_lt h_47_49
                  if h_49_50 : i.val < 50 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_49_50) h_47_49ge) : i = ⟨49, by decide⟩)]; exact classEquiv_49
                  else
                    have h_49_50ge : 50 ≤ i.val := Nat.le_of_not_lt h_49_50
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_51) h_49_50ge) : i = ⟨50, by decide⟩)]; exact classEquiv_50
      else
        have h_0_51ge : 51 ≤ i.val := Nat.le_of_not_lt h_0_51
        if h_51_76 : i.val < 76 then
          if h_51_63 : i.val < 63 then
            if h_51_57 : i.val < 57 then
              if h_51_54 : i.val < 54 then
                if h_51_52 : i.val < 52 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_51_52) h_0_51ge) : i = ⟨51, by decide⟩)]; exact classEquiv_51
                else
                  have h_51_52ge : 52 ≤ i.val := Nat.le_of_not_lt h_51_52
                  if h_52_53 : i.val < 53 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_52_53) h_51_52ge) : i = ⟨52, by decide⟩)]; exact classEquiv_52
                  else
                    have h_52_53ge : 53 ≤ i.val := Nat.le_of_not_lt h_52_53
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_51_54) h_52_53ge) : i = ⟨53, by decide⟩)]; exact classEquiv_53
              else
                have h_51_54ge : 54 ≤ i.val := Nat.le_of_not_lt h_51_54
                if h_54_55 : i.val < 55 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_54_55) h_51_54ge) : i = ⟨54, by decide⟩)]; exact classEquiv_54
                else
                  have h_54_55ge : 55 ≤ i.val := Nat.le_of_not_lt h_54_55
                  if h_55_56 : i.val < 56 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_55_56) h_54_55ge) : i = ⟨55, by decide⟩)]; exact classEquiv_55
                  else
                    have h_55_56ge : 56 ≤ i.val := Nat.le_of_not_lt h_55_56
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_51_57) h_55_56ge) : i = ⟨56, by decide⟩)]; exact classEquiv_56
            else
              have h_51_57ge : 57 ≤ i.val := Nat.le_of_not_lt h_51_57
              if h_57_60 : i.val < 60 then
                if h_57_58 : i.val < 58 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_57_58) h_51_57ge) : i = ⟨57, by decide⟩)]; exact classEquiv_57
                else
                  have h_57_58ge : 58 ≤ i.val := Nat.le_of_not_lt h_57_58
                  if h_58_59 : i.val < 59 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_58_59) h_57_58ge) : i = ⟨58, by decide⟩)]; exact classEquiv_58
                  else
                    have h_58_59ge : 59 ≤ i.val := Nat.le_of_not_lt h_58_59
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_57_60) h_58_59ge) : i = ⟨59, by decide⟩)]; exact classEquiv_59
              else
                have h_57_60ge : 60 ≤ i.val := Nat.le_of_not_lt h_57_60
                if h_60_61 : i.val < 61 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_60_61) h_57_60ge) : i = ⟨60, by decide⟩)]; exact classEquiv_60
                else
                  have h_60_61ge : 61 ≤ i.val := Nat.le_of_not_lt h_60_61
                  if h_61_62 : i.val < 62 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_61_62) h_60_61ge) : i = ⟨61, by decide⟩)]; exact classEquiv_61
                  else
                    have h_61_62ge : 62 ≤ i.val := Nat.le_of_not_lt h_61_62
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_51_63) h_61_62ge) : i = ⟨62, by decide⟩)]; exact classEquiv_62
          else
            have h_51_63ge : 63 ≤ i.val := Nat.le_of_not_lt h_51_63
            if h_63_69 : i.val < 69 then
              if h_63_66 : i.val < 66 then
                if h_63_64 : i.val < 64 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_64) h_51_63ge) : i = ⟨63, by decide⟩)]; exact classEquiv_63
                else
                  have h_63_64ge : 64 ≤ i.val := Nat.le_of_not_lt h_63_64
                  if h_64_65 : i.val < 65 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_64_65) h_63_64ge) : i = ⟨64, by decide⟩)]; exact classEquiv_64
                  else
                    have h_64_65ge : 65 ≤ i.val := Nat.le_of_not_lt h_64_65
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_66) h_64_65ge) : i = ⟨65, by decide⟩)]; exact classEquiv_65
              else
                have h_63_66ge : 66 ≤ i.val := Nat.le_of_not_lt h_63_66
                if h_66_67 : i.val < 67 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_66_67) h_63_66ge) : i = ⟨66, by decide⟩)]; exact classEquiv_66
                else
                  have h_66_67ge : 67 ≤ i.val := Nat.le_of_not_lt h_66_67
                  if h_67_68 : i.val < 68 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_67_68) h_66_67ge) : i = ⟨67, by decide⟩)]; exact classEquiv_67
                  else
                    have h_67_68ge : 68 ≤ i.val := Nat.le_of_not_lt h_67_68
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_63_69) h_67_68ge) : i = ⟨68, by decide⟩)]; exact classEquiv_68
            else
              have h_63_69ge : 69 ≤ i.val := Nat.le_of_not_lt h_63_69
              if h_69_72 : i.val < 72 then
                if h_69_70 : i.val < 70 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_70) h_63_69ge) : i = ⟨69, by decide⟩)]; exact classEquiv_69
                else
                  have h_69_70ge : 70 ≤ i.val := Nat.le_of_not_lt h_69_70
                  if h_70_71 : i.val < 71 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_70_71) h_69_70ge) : i = ⟨70, by decide⟩)]; exact classEquiv_70
                  else
                    have h_70_71ge : 71 ≤ i.val := Nat.le_of_not_lt h_70_71
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_69_72) h_70_71ge) : i = ⟨71, by decide⟩)]; exact classEquiv_71
              else
                have h_69_72ge : 72 ≤ i.val := Nat.le_of_not_lt h_69_72
                if h_72_74 : i.val < 74 then
                  if h_72_73 : i.val < 73 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_73) h_69_72ge) : i = ⟨72, by decide⟩)]; exact classEquiv_72
                  else
                    have h_72_73ge : 73 ≤ i.val := Nat.le_of_not_lt h_72_73
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_72_74) h_72_73ge) : i = ⟨73, by decide⟩)]; exact classEquiv_73
                else
                  have h_72_74ge : 74 ≤ i.val := Nat.le_of_not_lt h_72_74
                  if h_74_75 : i.val < 75 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_74_75) h_72_74ge) : i = ⟨74, by decide⟩)]; exact classEquiv_74
                  else
                    have h_74_75ge : 75 ≤ i.val := Nat.le_of_not_lt h_74_75
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_51_76) h_74_75ge) : i = ⟨75, by decide⟩)]; exact classEquiv_75
        else
          have h_51_76ge : 76 ≤ i.val := Nat.le_of_not_lt h_51_76
          if h_76_89 : i.val < 89 then
            if h_76_82 : i.val < 82 then
              if h_76_79 : i.val < 79 then
                if h_76_77 : i.val < 77 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_77) h_51_76ge) : i = ⟨76, by decide⟩)]; exact classEquiv_76
                else
                  have h_76_77ge : 77 ≤ i.val := Nat.le_of_not_lt h_76_77
                  if h_77_78 : i.val < 78 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_77_78) h_76_77ge) : i = ⟨77, by decide⟩)]; exact classEquiv_77
                  else
                    have h_77_78ge : 78 ≤ i.val := Nat.le_of_not_lt h_77_78
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_79) h_77_78ge) : i = ⟨78, by decide⟩)]; exact classEquiv_78
              else
                have h_76_79ge : 79 ≤ i.val := Nat.le_of_not_lt h_76_79
                if h_79_80 : i.val < 80 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_79_80) h_76_79ge) : i = ⟨79, by decide⟩)]; exact classEquiv_79
                else
                  have h_79_80ge : 80 ≤ i.val := Nat.le_of_not_lt h_79_80
                  if h_80_81 : i.val < 81 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_80_81) h_79_80ge) : i = ⟨80, by decide⟩)]; exact classEquiv_80
                  else
                    have h_80_81ge : 81 ≤ i.val := Nat.le_of_not_lt h_80_81
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_82) h_80_81ge) : i = ⟨81, by decide⟩)]; exact classEquiv_81
            else
              have h_76_82ge : 82 ≤ i.val := Nat.le_of_not_lt h_76_82
              if h_82_85 : i.val < 85 then
                if h_82_83 : i.val < 83 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_83) h_76_82ge) : i = ⟨82, by decide⟩)]; exact classEquiv_82
                else
                  have h_82_83ge : 83 ≤ i.val := Nat.le_of_not_lt h_82_83
                  if h_83_84 : i.val < 84 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_83_84) h_82_83ge) : i = ⟨83, by decide⟩)]; exact classEquiv_83
                  else
                    have h_83_84ge : 84 ≤ i.val := Nat.le_of_not_lt h_83_84
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_82_85) h_83_84ge) : i = ⟨84, by decide⟩)]; exact classEquiv_84
              else
                have h_82_85ge : 85 ≤ i.val := Nat.le_of_not_lt h_82_85
                if h_85_87 : i.val < 87 then
                  if h_85_86 : i.val < 86 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_86) h_82_85ge) : i = ⟨85, by decide⟩)]; exact classEquiv_85
                  else
                    have h_85_86ge : 86 ≤ i.val := Nat.le_of_not_lt h_85_86
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_85_87) h_85_86ge) : i = ⟨86, by decide⟩)]; exact classEquiv_86
                else
                  have h_85_87ge : 87 ≤ i.val := Nat.le_of_not_lt h_85_87
                  if h_87_88 : i.val < 88 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_87_88) h_85_87ge) : i = ⟨87, by decide⟩)]; exact classEquiv_87
                  else
                    have h_87_88ge : 88 ≤ i.val := Nat.le_of_not_lt h_87_88
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_76_89) h_87_88ge) : i = ⟨88, by decide⟩)]; exact classEquiv_88
          else
            have h_76_89ge : 89 ≤ i.val := Nat.le_of_not_lt h_76_89
            if h_89_95 : i.val < 95 then
              if h_89_92 : i.val < 92 then
                if h_89_90 : i.val < 90 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_90) h_76_89ge) : i = ⟨89, by decide⟩)]; exact classEquiv_89
                else
                  have h_89_90ge : 90 ≤ i.val := Nat.le_of_not_lt h_89_90
                  if h_90_91 : i.val < 91 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_90_91) h_89_90ge) : i = ⟨90, by decide⟩)]; exact classEquiv_90
                  else
                    have h_90_91ge : 91 ≤ i.val := Nat.le_of_not_lt h_90_91
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_92) h_90_91ge) : i = ⟨91, by decide⟩)]; exact classEquiv_91
              else
                have h_89_92ge : 92 ≤ i.val := Nat.le_of_not_lt h_89_92
                if h_92_93 : i.val < 93 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_92_93) h_89_92ge) : i = ⟨92, by decide⟩)]; exact classEquiv_92
                else
                  have h_92_93ge : 93 ≤ i.val := Nat.le_of_not_lt h_92_93
                  if h_93_94 : i.val < 94 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_93_94) h_92_93ge) : i = ⟨93, by decide⟩)]; exact classEquiv_93
                  else
                    have h_93_94ge : 94 ≤ i.val := Nat.le_of_not_lt h_93_94
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_89_95) h_93_94ge) : i = ⟨94, by decide⟩)]; exact classEquiv_94
            else
              have h_89_95ge : 95 ≤ i.val := Nat.le_of_not_lt h_89_95
              if h_95_98 : i.val < 98 then
                if h_95_96 : i.val < 96 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_96) h_89_95ge) : i = ⟨95, by decide⟩)]; exact classEquiv_95
                else
                  have h_95_96ge : 96 ≤ i.val := Nat.le_of_not_lt h_95_96
                  if h_96_97 : i.val < 97 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_96_97) h_95_96ge) : i = ⟨96, by decide⟩)]; exact classEquiv_96
                  else
                    have h_96_97ge : 97 ≤ i.val := Nat.le_of_not_lt h_96_97
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_95_98) h_96_97ge) : i = ⟨97, by decide⟩)]; exact classEquiv_97
              else
                have h_95_98ge : 98 ≤ i.val := Nat.le_of_not_lt h_95_98
                if h_98_100 : i.val < 100 then
                  if h_98_99 : i.val < 99 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_99) h_95_98ge) : i = ⟨98, by decide⟩)]; exact classEquiv_98
                  else
                    have h_98_99ge : 99 ≤ i.val := Nat.le_of_not_lt h_98_99
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_98_100) h_98_99ge) : i = ⟨99, by decide⟩)]; exact classEquiv_99
                else
                  have h_98_100ge : 100 ≤ i.val := Nat.le_of_not_lt h_98_100
                  if h_100_101 : i.val < 101 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_100_101) h_98_100ge) : i = ⟨100, by decide⟩)]; exact classEquiv_100
                  else
                    have h_100_101ge : 101 ≤ i.val := Nat.le_of_not_lt h_100_101
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_102) h_100_101ge) : i = ⟨101, by decide⟩)]; exact classEquiv_101
    else
      have h_0_102ge : 102 ≤ i.val := Nat.le_of_not_lt h_0_102
      if h_102_153 : i.val < 153 then
        if h_102_127 : i.val < 127 then
          if h_102_114 : i.val < 114 then
            if h_102_108 : i.val < 108 then
              if h_102_105 : i.val < 105 then
                if h_102_103 : i.val < 103 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_103) h_0_102ge) : i = ⟨102, by decide⟩)]; exact classEquiv_102
                else
                  have h_102_103ge : 103 ≤ i.val := Nat.le_of_not_lt h_102_103
                  if h_103_104 : i.val < 104 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_103_104) h_102_103ge) : i = ⟨103, by decide⟩)]; exact classEquiv_103
                  else
                    have h_103_104ge : 104 ≤ i.val := Nat.le_of_not_lt h_103_104
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_105) h_103_104ge) : i = ⟨104, by decide⟩)]; exact classEquiv_104
              else
                have h_102_105ge : 105 ≤ i.val := Nat.le_of_not_lt h_102_105
                if h_105_106 : i.val < 106 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_105_106) h_102_105ge) : i = ⟨105, by decide⟩)]; exact classEquiv_105
                else
                  have h_105_106ge : 106 ≤ i.val := Nat.le_of_not_lt h_105_106
                  if h_106_107 : i.val < 107 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_106_107) h_105_106ge) : i = ⟨106, by decide⟩)]; exact classEquiv_106
                  else
                    have h_106_107ge : 107 ≤ i.val := Nat.le_of_not_lt h_106_107
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_108) h_106_107ge) : i = ⟨107, by decide⟩)]; exact classEquiv_107
            else
              have h_102_108ge : 108 ≤ i.val := Nat.le_of_not_lt h_102_108
              if h_108_111 : i.val < 111 then
                if h_108_109 : i.val < 109 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_108_109) h_102_108ge) : i = ⟨108, by decide⟩)]; exact classEquiv_108
                else
                  have h_108_109ge : 109 ≤ i.val := Nat.le_of_not_lt h_108_109
                  if h_109_110 : i.val < 110 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_109_110) h_108_109ge) : i = ⟨109, by decide⟩)]; exact classEquiv_109
                  else
                    have h_109_110ge : 110 ≤ i.val := Nat.le_of_not_lt h_109_110
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_108_111) h_109_110ge) : i = ⟨110, by decide⟩)]; exact classEquiv_110
              else
                have h_108_111ge : 111 ≤ i.val := Nat.le_of_not_lt h_108_111
                if h_111_112 : i.val < 112 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_111_112) h_108_111ge) : i = ⟨111, by decide⟩)]; exact classEquiv_111
                else
                  have h_111_112ge : 112 ≤ i.val := Nat.le_of_not_lt h_111_112
                  if h_112_113 : i.val < 113 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_112_113) h_111_112ge) : i = ⟨112, by decide⟩)]; exact classEquiv_112
                  else
                    have h_112_113ge : 113 ≤ i.val := Nat.le_of_not_lt h_112_113
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_114) h_112_113ge) : i = ⟨113, by decide⟩)]; exact classEquiv_113
          else
            have h_102_114ge : 114 ≤ i.val := Nat.le_of_not_lt h_102_114
            if h_114_120 : i.val < 120 then
              if h_114_117 : i.val < 117 then
                if h_114_115 : i.val < 115 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_114_115) h_102_114ge) : i = ⟨114, by decide⟩)]; exact classEquiv_114
                else
                  have h_114_115ge : 115 ≤ i.val := Nat.le_of_not_lt h_114_115
                  if h_115_116 : i.val < 116 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_115_116) h_114_115ge) : i = ⟨115, by decide⟩)]; exact classEquiv_115
                  else
                    have h_115_116ge : 116 ≤ i.val := Nat.le_of_not_lt h_115_116
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_114_117) h_115_116ge) : i = ⟨116, by decide⟩)]; exact classEquiv_116
              else
                have h_114_117ge : 117 ≤ i.val := Nat.le_of_not_lt h_114_117
                if h_117_118 : i.val < 118 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_117_118) h_114_117ge) : i = ⟨117, by decide⟩)]; exact classEquiv_117
                else
                  have h_117_118ge : 118 ≤ i.val := Nat.le_of_not_lt h_117_118
                  if h_118_119 : i.val < 119 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_118_119) h_117_118ge) : i = ⟨118, by decide⟩)]; exact classEquiv_118
                  else
                    have h_118_119ge : 119 ≤ i.val := Nat.le_of_not_lt h_118_119
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_114_120) h_118_119ge) : i = ⟨119, by decide⟩)]; exact classEquiv_119
            else
              have h_114_120ge : 120 ≤ i.val := Nat.le_of_not_lt h_114_120
              if h_120_123 : i.val < 123 then
                if h_120_121 : i.val < 121 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_120_121) h_114_120ge) : i = ⟨120, by decide⟩)]; exact classEquiv_120
                else
                  have h_120_121ge : 121 ≤ i.val := Nat.le_of_not_lt h_120_121
                  if h_121_122 : i.val < 122 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_121_122) h_120_121ge) : i = ⟨121, by decide⟩)]; exact classEquiv_121
                  else
                    have h_121_122ge : 122 ≤ i.val := Nat.le_of_not_lt h_121_122
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_120_123) h_121_122ge) : i = ⟨122, by decide⟩)]; exact classEquiv_122
              else
                have h_120_123ge : 123 ≤ i.val := Nat.le_of_not_lt h_120_123
                if h_123_125 : i.val < 125 then
                  if h_123_124 : i.val < 124 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_123_124) h_120_123ge) : i = ⟨123, by decide⟩)]; exact classEquiv_123
                  else
                    have h_123_124ge : 124 ≤ i.val := Nat.le_of_not_lt h_123_124
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_123_125) h_123_124ge) : i = ⟨124, by decide⟩)]; exact classEquiv_124
                else
                  have h_123_125ge : 125 ≤ i.val := Nat.le_of_not_lt h_123_125
                  if h_125_126 : i.val < 126 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_125_126) h_123_125ge) : i = ⟨125, by decide⟩)]; exact classEquiv_125
                  else
                    have h_125_126ge : 126 ≤ i.val := Nat.le_of_not_lt h_125_126
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_127) h_125_126ge) : i = ⟨126, by decide⟩)]; exact classEquiv_126
        else
          have h_102_127ge : 127 ≤ i.val := Nat.le_of_not_lt h_102_127
          if h_127_140 : i.val < 140 then
            if h_127_133 : i.val < 133 then
              if h_127_130 : i.val < 130 then
                if h_127_128 : i.val < 128 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_127_128) h_102_127ge) : i = ⟨127, by decide⟩)]; exact classEquiv_127
                else
                  have h_127_128ge : 128 ≤ i.val := Nat.le_of_not_lt h_127_128
                  if h_128_129 : i.val < 129 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_128_129) h_127_128ge) : i = ⟨128, by decide⟩)]; exact classEquiv_128
                  else
                    have h_128_129ge : 129 ≤ i.val := Nat.le_of_not_lt h_128_129
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_127_130) h_128_129ge) : i = ⟨129, by decide⟩)]; exact classEquiv_129
              else
                have h_127_130ge : 130 ≤ i.val := Nat.le_of_not_lt h_127_130
                if h_130_131 : i.val < 131 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_130_131) h_127_130ge) : i = ⟨130, by decide⟩)]; exact classEquiv_130
                else
                  have h_130_131ge : 131 ≤ i.val := Nat.le_of_not_lt h_130_131
                  if h_131_132 : i.val < 132 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_131_132) h_130_131ge) : i = ⟨131, by decide⟩)]; exact classEquiv_131
                  else
                    have h_131_132ge : 132 ≤ i.val := Nat.le_of_not_lt h_131_132
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_127_133) h_131_132ge) : i = ⟨132, by decide⟩)]; exact classEquiv_132
            else
              have h_127_133ge : 133 ≤ i.val := Nat.le_of_not_lt h_127_133
              if h_133_136 : i.val < 136 then
                if h_133_134 : i.val < 134 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_133_134) h_127_133ge) : i = ⟨133, by decide⟩)]; exact classEquiv_133
                else
                  have h_133_134ge : 134 ≤ i.val := Nat.le_of_not_lt h_133_134
                  if h_134_135 : i.val < 135 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_134_135) h_133_134ge) : i = ⟨134, by decide⟩)]; exact classEquiv_134
                  else
                    have h_134_135ge : 135 ≤ i.val := Nat.le_of_not_lt h_134_135
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_133_136) h_134_135ge) : i = ⟨135, by decide⟩)]; exact classEquiv_135
              else
                have h_133_136ge : 136 ≤ i.val := Nat.le_of_not_lt h_133_136
                if h_136_138 : i.val < 138 then
                  if h_136_137 : i.val < 137 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_136_137) h_133_136ge) : i = ⟨136, by decide⟩)]; exact classEquiv_136
                  else
                    have h_136_137ge : 137 ≤ i.val := Nat.le_of_not_lt h_136_137
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_136_138) h_136_137ge) : i = ⟨137, by decide⟩)]; exact classEquiv_137
                else
                  have h_136_138ge : 138 ≤ i.val := Nat.le_of_not_lt h_136_138
                  if h_138_139 : i.val < 139 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_138_139) h_136_138ge) : i = ⟨138, by decide⟩)]; exact classEquiv_138
                  else
                    have h_138_139ge : 139 ≤ i.val := Nat.le_of_not_lt h_138_139
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_127_140) h_138_139ge) : i = ⟨139, by decide⟩)]; exact classEquiv_139
          else
            have h_127_140ge : 140 ≤ i.val := Nat.le_of_not_lt h_127_140
            if h_140_146 : i.val < 146 then
              if h_140_143 : i.val < 143 then
                if h_140_141 : i.val < 141 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_140_141) h_127_140ge) : i = ⟨140, by decide⟩)]; exact classEquiv_140
                else
                  have h_140_141ge : 141 ≤ i.val := Nat.le_of_not_lt h_140_141
                  if h_141_142 : i.val < 142 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_141_142) h_140_141ge) : i = ⟨141, by decide⟩)]; exact classEquiv_141
                  else
                    have h_141_142ge : 142 ≤ i.val := Nat.le_of_not_lt h_141_142
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_140_143) h_141_142ge) : i = ⟨142, by decide⟩)]; exact classEquiv_142
              else
                have h_140_143ge : 143 ≤ i.val := Nat.le_of_not_lt h_140_143
                if h_143_144 : i.val < 144 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_143_144) h_140_143ge) : i = ⟨143, by decide⟩)]; exact classEquiv_143
                else
                  have h_143_144ge : 144 ≤ i.val := Nat.le_of_not_lt h_143_144
                  if h_144_145 : i.val < 145 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_144_145) h_143_144ge) : i = ⟨144, by decide⟩)]; exact classEquiv_144
                  else
                    have h_144_145ge : 145 ≤ i.val := Nat.le_of_not_lt h_144_145
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_140_146) h_144_145ge) : i = ⟨145, by decide⟩)]; exact classEquiv_145
            else
              have h_140_146ge : 146 ≤ i.val := Nat.le_of_not_lt h_140_146
              if h_146_149 : i.val < 149 then
                if h_146_147 : i.val < 147 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_146_147) h_140_146ge) : i = ⟨146, by decide⟩)]; exact classEquiv_146
                else
                  have h_146_147ge : 147 ≤ i.val := Nat.le_of_not_lt h_146_147
                  if h_147_148 : i.val < 148 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_147_148) h_146_147ge) : i = ⟨147, by decide⟩)]; exact classEquiv_147
                  else
                    have h_147_148ge : 148 ≤ i.val := Nat.le_of_not_lt h_147_148
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_146_149) h_147_148ge) : i = ⟨148, by decide⟩)]; exact classEquiv_148
              else
                have h_146_149ge : 149 ≤ i.val := Nat.le_of_not_lt h_146_149
                if h_149_151 : i.val < 151 then
                  if h_149_150 : i.val < 150 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_149_150) h_146_149ge) : i = ⟨149, by decide⟩)]; exact classEquiv_149
                  else
                    have h_149_150ge : 150 ≤ i.val := Nat.le_of_not_lt h_149_150
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_149_151) h_149_150ge) : i = ⟨150, by decide⟩)]; exact classEquiv_150
                else
                  have h_149_151ge : 151 ≤ i.val := Nat.le_of_not_lt h_149_151
                  if h_151_152 : i.val < 152 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_151_152) h_149_151ge) : i = ⟨151, by decide⟩)]; exact classEquiv_151
                  else
                    have h_151_152ge : 152 ≤ i.val := Nat.le_of_not_lt h_151_152
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_102_153) h_151_152ge) : i = ⟨152, by decide⟩)]; exact classEquiv_152
      else
        have h_102_153ge : 153 ≤ i.val := Nat.le_of_not_lt h_102_153
        if h_153_179 : i.val < 179 then
          if h_153_166 : i.val < 166 then
            if h_153_159 : i.val < 159 then
              if h_153_156 : i.val < 156 then
                if h_153_154 : i.val < 154 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_153_154) h_102_153ge) : i = ⟨153, by decide⟩)]; exact classEquiv_153
                else
                  have h_153_154ge : 154 ≤ i.val := Nat.le_of_not_lt h_153_154
                  if h_154_155 : i.val < 155 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_154_155) h_153_154ge) : i = ⟨154, by decide⟩)]; exact classEquiv_154
                  else
                    have h_154_155ge : 155 ≤ i.val := Nat.le_of_not_lt h_154_155
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_153_156) h_154_155ge) : i = ⟨155, by decide⟩)]; exact classEquiv_155
              else
                have h_153_156ge : 156 ≤ i.val := Nat.le_of_not_lt h_153_156
                if h_156_157 : i.val < 157 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_156_157) h_153_156ge) : i = ⟨156, by decide⟩)]; exact classEquiv_156
                else
                  have h_156_157ge : 157 ≤ i.val := Nat.le_of_not_lt h_156_157
                  if h_157_158 : i.val < 158 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_157_158) h_156_157ge) : i = ⟨157, by decide⟩)]; exact classEquiv_157
                  else
                    have h_157_158ge : 158 ≤ i.val := Nat.le_of_not_lt h_157_158
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_153_159) h_157_158ge) : i = ⟨158, by decide⟩)]; exact classEquiv_158
            else
              have h_153_159ge : 159 ≤ i.val := Nat.le_of_not_lt h_153_159
              if h_159_162 : i.val < 162 then
                if h_159_160 : i.val < 160 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_159_160) h_153_159ge) : i = ⟨159, by decide⟩)]; exact classEquiv_159
                else
                  have h_159_160ge : 160 ≤ i.val := Nat.le_of_not_lt h_159_160
                  if h_160_161 : i.val < 161 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_160_161) h_159_160ge) : i = ⟨160, by decide⟩)]; exact classEquiv_160
                  else
                    have h_160_161ge : 161 ≤ i.val := Nat.le_of_not_lt h_160_161
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_159_162) h_160_161ge) : i = ⟨161, by decide⟩)]; exact classEquiv_161
              else
                have h_159_162ge : 162 ≤ i.val := Nat.le_of_not_lt h_159_162
                if h_162_164 : i.val < 164 then
                  if h_162_163 : i.val < 163 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_162_163) h_159_162ge) : i = ⟨162, by decide⟩)]; exact classEquiv_162
                  else
                    have h_162_163ge : 163 ≤ i.val := Nat.le_of_not_lt h_162_163
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_162_164) h_162_163ge) : i = ⟨163, by decide⟩)]; exact classEquiv_163
                else
                  have h_162_164ge : 164 ≤ i.val := Nat.le_of_not_lt h_162_164
                  if h_164_165 : i.val < 165 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_164_165) h_162_164ge) : i = ⟨164, by decide⟩)]; exact classEquiv_164
                  else
                    have h_164_165ge : 165 ≤ i.val := Nat.le_of_not_lt h_164_165
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_153_166) h_164_165ge) : i = ⟨165, by decide⟩)]; exact classEquiv_165
          else
            have h_153_166ge : 166 ≤ i.val := Nat.le_of_not_lt h_153_166
            if h_166_172 : i.val < 172 then
              if h_166_169 : i.val < 169 then
                if h_166_167 : i.val < 167 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_166_167) h_153_166ge) : i = ⟨166, by decide⟩)]; exact classEquiv_166
                else
                  have h_166_167ge : 167 ≤ i.val := Nat.le_of_not_lt h_166_167
                  if h_167_168 : i.val < 168 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_167_168) h_166_167ge) : i = ⟨167, by decide⟩)]; exact classEquiv_167
                  else
                    have h_167_168ge : 168 ≤ i.val := Nat.le_of_not_lt h_167_168
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_166_169) h_167_168ge) : i = ⟨168, by decide⟩)]; exact classEquiv_168
              else
                have h_166_169ge : 169 ≤ i.val := Nat.le_of_not_lt h_166_169
                if h_169_170 : i.val < 170 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_169_170) h_166_169ge) : i = ⟨169, by decide⟩)]; exact classEquiv_169
                else
                  have h_169_170ge : 170 ≤ i.val := Nat.le_of_not_lt h_169_170
                  if h_170_171 : i.val < 171 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_170_171) h_169_170ge) : i = ⟨170, by decide⟩)]; exact classEquiv_170
                  else
                    have h_170_171ge : 171 ≤ i.val := Nat.le_of_not_lt h_170_171
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_166_172) h_170_171ge) : i = ⟨171, by decide⟩)]; exact classEquiv_171
            else
              have h_166_172ge : 172 ≤ i.val := Nat.le_of_not_lt h_166_172
              if h_172_175 : i.val < 175 then
                if h_172_173 : i.val < 173 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_172_173) h_166_172ge) : i = ⟨172, by decide⟩)]; exact classEquiv_172
                else
                  have h_172_173ge : 173 ≤ i.val := Nat.le_of_not_lt h_172_173
                  if h_173_174 : i.val < 174 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_173_174) h_172_173ge) : i = ⟨173, by decide⟩)]; exact classEquiv_173
                  else
                    have h_173_174ge : 174 ≤ i.val := Nat.le_of_not_lt h_173_174
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_172_175) h_173_174ge) : i = ⟨174, by decide⟩)]; exact classEquiv_174
              else
                have h_172_175ge : 175 ≤ i.val := Nat.le_of_not_lt h_172_175
                if h_175_177 : i.val < 177 then
                  if h_175_176 : i.val < 176 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_175_176) h_172_175ge) : i = ⟨175, by decide⟩)]; exact classEquiv_175
                  else
                    have h_175_176ge : 176 ≤ i.val := Nat.le_of_not_lt h_175_176
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_175_177) h_175_176ge) : i = ⟨176, by decide⟩)]; exact classEquiv_176
                else
                  have h_175_177ge : 177 ≤ i.val := Nat.le_of_not_lt h_175_177
                  if h_177_178 : i.val < 178 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_177_178) h_175_177ge) : i = ⟨177, by decide⟩)]; exact classEquiv_177
                  else
                    have h_177_178ge : 178 ≤ i.val := Nat.le_of_not_lt h_177_178
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_153_179) h_177_178ge) : i = ⟨178, by decide⟩)]; exact classEquiv_178
        else
          have h_153_179ge : 179 ≤ i.val := Nat.le_of_not_lt h_153_179
          if h_179_192 : i.val < 192 then
            if h_179_185 : i.val < 185 then
              if h_179_182 : i.val < 182 then
                if h_179_180 : i.val < 180 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_179_180) h_153_179ge) : i = ⟨179, by decide⟩)]; exact classEquiv_179
                else
                  have h_179_180ge : 180 ≤ i.val := Nat.le_of_not_lt h_179_180
                  if h_180_181 : i.val < 181 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_180_181) h_179_180ge) : i = ⟨180, by decide⟩)]; exact classEquiv_180
                  else
                    have h_180_181ge : 181 ≤ i.val := Nat.le_of_not_lt h_180_181
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_179_182) h_180_181ge) : i = ⟨181, by decide⟩)]; exact classEquiv_181
              else
                have h_179_182ge : 182 ≤ i.val := Nat.le_of_not_lt h_179_182
                if h_182_183 : i.val < 183 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_182_183) h_179_182ge) : i = ⟨182, by decide⟩)]; exact classEquiv_182
                else
                  have h_182_183ge : 183 ≤ i.val := Nat.le_of_not_lt h_182_183
                  if h_183_184 : i.val < 184 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_183_184) h_182_183ge) : i = ⟨183, by decide⟩)]; exact classEquiv_183
                  else
                    have h_183_184ge : 184 ≤ i.val := Nat.le_of_not_lt h_183_184
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_179_185) h_183_184ge) : i = ⟨184, by decide⟩)]; exact classEquiv_184
            else
              have h_179_185ge : 185 ≤ i.val := Nat.le_of_not_lt h_179_185
              if h_185_188 : i.val < 188 then
                if h_185_186 : i.val < 186 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_185_186) h_179_185ge) : i = ⟨185, by decide⟩)]; exact classEquiv_185
                else
                  have h_185_186ge : 186 ≤ i.val := Nat.le_of_not_lt h_185_186
                  if h_186_187 : i.val < 187 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_186_187) h_185_186ge) : i = ⟨186, by decide⟩)]; exact classEquiv_186
                  else
                    have h_186_187ge : 187 ≤ i.val := Nat.le_of_not_lt h_186_187
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_185_188) h_186_187ge) : i = ⟨187, by decide⟩)]; exact classEquiv_187
              else
                have h_185_188ge : 188 ≤ i.val := Nat.le_of_not_lt h_185_188
                if h_188_190 : i.val < 190 then
                  if h_188_189 : i.val < 189 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_188_189) h_185_188ge) : i = ⟨188, by decide⟩)]; exact classEquiv_188
                  else
                    have h_188_189ge : 189 ≤ i.val := Nat.le_of_not_lt h_188_189
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_188_190) h_188_189ge) : i = ⟨189, by decide⟩)]; exact classEquiv_189
                else
                  have h_188_190ge : 190 ≤ i.val := Nat.le_of_not_lt h_188_190
                  if h_190_191 : i.val < 191 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_190_191) h_188_190ge) : i = ⟨190, by decide⟩)]; exact classEquiv_190
                  else
                    have h_190_191ge : 191 ≤ i.val := Nat.le_of_not_lt h_190_191
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_179_192) h_190_191ge) : i = ⟨191, by decide⟩)]; exact classEquiv_191
          else
            have h_179_192ge : 192 ≤ i.val := Nat.le_of_not_lt h_179_192
            if h_192_198 : i.val < 198 then
              if h_192_195 : i.val < 195 then
                if h_192_193 : i.val < 193 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_192_193) h_179_192ge) : i = ⟨192, by decide⟩)]; exact classEquiv_192
                else
                  have h_192_193ge : 193 ≤ i.val := Nat.le_of_not_lt h_192_193
                  if h_193_194 : i.val < 194 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_193_194) h_192_193ge) : i = ⟨193, by decide⟩)]; exact classEquiv_193
                  else
                    have h_193_194ge : 194 ≤ i.val := Nat.le_of_not_lt h_193_194
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_192_195) h_193_194ge) : i = ⟨194, by decide⟩)]; exact classEquiv_194
              else
                have h_192_195ge : 195 ≤ i.val := Nat.le_of_not_lt h_192_195
                if h_195_196 : i.val < 196 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_195_196) h_192_195ge) : i = ⟨195, by decide⟩)]; exact classEquiv_195
                else
                  have h_195_196ge : 196 ≤ i.val := Nat.le_of_not_lt h_195_196
                  if h_196_197 : i.val < 197 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_196_197) h_195_196ge) : i = ⟨196, by decide⟩)]; exact classEquiv_196
                  else
                    have h_196_197ge : 197 ≤ i.val := Nat.le_of_not_lt h_196_197
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_192_198) h_196_197ge) : i = ⟨197, by decide⟩)]; exact classEquiv_197
            else
              have h_192_198ge : 198 ≤ i.val := Nat.le_of_not_lt h_192_198
              if h_198_201 : i.val < 201 then
                if h_198_199 : i.val < 199 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_198_199) h_192_198ge) : i = ⟨198, by decide⟩)]; exact classEquiv_198
                else
                  have h_198_199ge : 199 ≤ i.val := Nat.le_of_not_lt h_198_199
                  if h_199_200 : i.val < 200 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_199_200) h_198_199ge) : i = ⟨199, by decide⟩)]; exact classEquiv_199
                  else
                    have h_199_200ge : 200 ≤ i.val := Nat.le_of_not_lt h_199_200
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_198_201) h_199_200ge) : i = ⟨200, by decide⟩)]; exact classEquiv_200
              else
                have h_198_201ge : 201 ≤ i.val := Nat.le_of_not_lt h_198_201
                if h_201_203 : i.val < 203 then
                  if h_201_202 : i.val < 202 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_201_202) h_198_201ge) : i = ⟨201, by decide⟩)]; exact classEquiv_201
                  else
                    have h_201_202ge : 202 ≤ i.val := Nat.le_of_not_lt h_201_202
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_201_203) h_201_202ge) : i = ⟨202, by decide⟩)]; exact classEquiv_202
                else
                  have h_201_203ge : 203 ≤ i.val := Nat.le_of_not_lt h_201_203
                  if h_203_204 : i.val < 204 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_203_204) h_201_203ge) : i = ⟨203, by decide⟩)]; exact classEquiv_203
                  else
                    have h_203_204ge : 204 ≤ i.val := Nat.le_of_not_lt h_203_204
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_0_205) h_203_204ge) : i = ⟨204, by decide⟩)]; exact classEquiv_204
  else
    have h_0_205ge : 205 ≤ i.val := Nat.le_of_not_lt h_0_205
    if h_205_307 : i.val < 307 then
      if h_205_256 : i.val < 256 then
        if h_205_230 : i.val < 230 then
          if h_205_217 : i.val < 217 then
            if h_205_211 : i.val < 211 then
              if h_205_208 : i.val < 208 then
                if h_205_206 : i.val < 206 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_205_206) h_0_205ge) : i = ⟨205, by decide⟩)]; exact classEquiv_205
                else
                  have h_205_206ge : 206 ≤ i.val := Nat.le_of_not_lt h_205_206
                  if h_206_207 : i.val < 207 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_206_207) h_205_206ge) : i = ⟨206, by decide⟩)]; exact classEquiv_206
                  else
                    have h_206_207ge : 207 ≤ i.val := Nat.le_of_not_lt h_206_207
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_205_208) h_206_207ge) : i = ⟨207, by decide⟩)]; exact classEquiv_207
              else
                have h_205_208ge : 208 ≤ i.val := Nat.le_of_not_lt h_205_208
                if h_208_209 : i.val < 209 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_208_209) h_205_208ge) : i = ⟨208, by decide⟩)]; exact classEquiv_208
                else
                  have h_208_209ge : 209 ≤ i.val := Nat.le_of_not_lt h_208_209
                  if h_209_210 : i.val < 210 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_209_210) h_208_209ge) : i = ⟨209, by decide⟩)]; exact classEquiv_209
                  else
                    have h_209_210ge : 210 ≤ i.val := Nat.le_of_not_lt h_209_210
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_205_211) h_209_210ge) : i = ⟨210, by decide⟩)]; exact classEquiv_210
            else
              have h_205_211ge : 211 ≤ i.val := Nat.le_of_not_lt h_205_211
              if h_211_214 : i.val < 214 then
                if h_211_212 : i.val < 212 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_211_212) h_205_211ge) : i = ⟨211, by decide⟩)]; exact classEquiv_211
                else
                  have h_211_212ge : 212 ≤ i.val := Nat.le_of_not_lt h_211_212
                  if h_212_213 : i.val < 213 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_212_213) h_211_212ge) : i = ⟨212, by decide⟩)]; exact classEquiv_212
                  else
                    have h_212_213ge : 213 ≤ i.val := Nat.le_of_not_lt h_212_213
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_211_214) h_212_213ge) : i = ⟨213, by decide⟩)]; exact classEquiv_213
              else
                have h_211_214ge : 214 ≤ i.val := Nat.le_of_not_lt h_211_214
                if h_214_215 : i.val < 215 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_214_215) h_211_214ge) : i = ⟨214, by decide⟩)]; exact classEquiv_214
                else
                  have h_214_215ge : 215 ≤ i.val := Nat.le_of_not_lt h_214_215
                  if h_215_216 : i.val < 216 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_215_216) h_214_215ge) : i = ⟨215, by decide⟩)]; exact classEquiv_215
                  else
                    have h_215_216ge : 216 ≤ i.val := Nat.le_of_not_lt h_215_216
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_205_217) h_215_216ge) : i = ⟨216, by decide⟩)]; exact classEquiv_216
          else
            have h_205_217ge : 217 ≤ i.val := Nat.le_of_not_lt h_205_217
            if h_217_223 : i.val < 223 then
              if h_217_220 : i.val < 220 then
                if h_217_218 : i.val < 218 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_217_218) h_205_217ge) : i = ⟨217, by decide⟩)]; exact classEquiv_217
                else
                  have h_217_218ge : 218 ≤ i.val := Nat.le_of_not_lt h_217_218
                  if h_218_219 : i.val < 219 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_218_219) h_217_218ge) : i = ⟨218, by decide⟩)]; exact classEquiv_218
                  else
                    have h_218_219ge : 219 ≤ i.val := Nat.le_of_not_lt h_218_219
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_217_220) h_218_219ge) : i = ⟨219, by decide⟩)]; exact classEquiv_219
              else
                have h_217_220ge : 220 ≤ i.val := Nat.le_of_not_lt h_217_220
                if h_220_221 : i.val < 221 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_220_221) h_217_220ge) : i = ⟨220, by decide⟩)]; exact classEquiv_220
                else
                  have h_220_221ge : 221 ≤ i.val := Nat.le_of_not_lt h_220_221
                  if h_221_222 : i.val < 222 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_221_222) h_220_221ge) : i = ⟨221, by decide⟩)]; exact classEquiv_221
                  else
                    have h_221_222ge : 222 ≤ i.val := Nat.le_of_not_lt h_221_222
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_217_223) h_221_222ge) : i = ⟨222, by decide⟩)]; exact classEquiv_222
            else
              have h_217_223ge : 223 ≤ i.val := Nat.le_of_not_lt h_217_223
              if h_223_226 : i.val < 226 then
                if h_223_224 : i.val < 224 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_223_224) h_217_223ge) : i = ⟨223, by decide⟩)]; exact classEquiv_223
                else
                  have h_223_224ge : 224 ≤ i.val := Nat.le_of_not_lt h_223_224
                  if h_224_225 : i.val < 225 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_224_225) h_223_224ge) : i = ⟨224, by decide⟩)]; exact classEquiv_224
                  else
                    have h_224_225ge : 225 ≤ i.val := Nat.le_of_not_lt h_224_225
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_223_226) h_224_225ge) : i = ⟨225, by decide⟩)]; exact classEquiv_225
              else
                have h_223_226ge : 226 ≤ i.val := Nat.le_of_not_lt h_223_226
                if h_226_228 : i.val < 228 then
                  if h_226_227 : i.val < 227 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_226_227) h_223_226ge) : i = ⟨226, by decide⟩)]; exact classEquiv_226
                  else
                    have h_226_227ge : 227 ≤ i.val := Nat.le_of_not_lt h_226_227
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_226_228) h_226_227ge) : i = ⟨227, by decide⟩)]; exact classEquiv_227
                else
                  have h_226_228ge : 228 ≤ i.val := Nat.le_of_not_lt h_226_228
                  if h_228_229 : i.val < 229 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_228_229) h_226_228ge) : i = ⟨228, by decide⟩)]; exact classEquiv_228
                  else
                    have h_228_229ge : 229 ≤ i.val := Nat.le_of_not_lt h_228_229
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_205_230) h_228_229ge) : i = ⟨229, by decide⟩)]; exact classEquiv_229
        else
          have h_205_230ge : 230 ≤ i.val := Nat.le_of_not_lt h_205_230
          if h_230_243 : i.val < 243 then
            if h_230_236 : i.val < 236 then
              if h_230_233 : i.val < 233 then
                if h_230_231 : i.val < 231 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_230_231) h_205_230ge) : i = ⟨230, by decide⟩)]; exact classEquiv_230
                else
                  have h_230_231ge : 231 ≤ i.val := Nat.le_of_not_lt h_230_231
                  if h_231_232 : i.val < 232 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_231_232) h_230_231ge) : i = ⟨231, by decide⟩)]; exact classEquiv_231
                  else
                    have h_231_232ge : 232 ≤ i.val := Nat.le_of_not_lt h_231_232
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_230_233) h_231_232ge) : i = ⟨232, by decide⟩)]; exact classEquiv_232
              else
                have h_230_233ge : 233 ≤ i.val := Nat.le_of_not_lt h_230_233
                if h_233_234 : i.val < 234 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_233_234) h_230_233ge) : i = ⟨233, by decide⟩)]; exact classEquiv_233
                else
                  have h_233_234ge : 234 ≤ i.val := Nat.le_of_not_lt h_233_234
                  if h_234_235 : i.val < 235 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_234_235) h_233_234ge) : i = ⟨234, by decide⟩)]; exact classEquiv_234
                  else
                    have h_234_235ge : 235 ≤ i.val := Nat.le_of_not_lt h_234_235
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_230_236) h_234_235ge) : i = ⟨235, by decide⟩)]; exact classEquiv_235
            else
              have h_230_236ge : 236 ≤ i.val := Nat.le_of_not_lt h_230_236
              if h_236_239 : i.val < 239 then
                if h_236_237 : i.val < 237 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_236_237) h_230_236ge) : i = ⟨236, by decide⟩)]; exact classEquiv_236
                else
                  have h_236_237ge : 237 ≤ i.val := Nat.le_of_not_lt h_236_237
                  if h_237_238 : i.val < 238 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_237_238) h_236_237ge) : i = ⟨237, by decide⟩)]; exact classEquiv_237
                  else
                    have h_237_238ge : 238 ≤ i.val := Nat.le_of_not_lt h_237_238
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_236_239) h_237_238ge) : i = ⟨238, by decide⟩)]; exact classEquiv_238
              else
                have h_236_239ge : 239 ≤ i.val := Nat.le_of_not_lt h_236_239
                if h_239_241 : i.val < 241 then
                  if h_239_240 : i.val < 240 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_239_240) h_236_239ge) : i = ⟨239, by decide⟩)]; exact classEquiv_239
                  else
                    have h_239_240ge : 240 ≤ i.val := Nat.le_of_not_lt h_239_240
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_239_241) h_239_240ge) : i = ⟨240, by decide⟩)]; exact classEquiv_240
                else
                  have h_239_241ge : 241 ≤ i.val := Nat.le_of_not_lt h_239_241
                  if h_241_242 : i.val < 242 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_241_242) h_239_241ge) : i = ⟨241, by decide⟩)]; exact classEquiv_241
                  else
                    have h_241_242ge : 242 ≤ i.val := Nat.le_of_not_lt h_241_242
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_230_243) h_241_242ge) : i = ⟨242, by decide⟩)]; exact classEquiv_242
          else
            have h_230_243ge : 243 ≤ i.val := Nat.le_of_not_lt h_230_243
            if h_243_249 : i.val < 249 then
              if h_243_246 : i.val < 246 then
                if h_243_244 : i.val < 244 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_243_244) h_230_243ge) : i = ⟨243, by decide⟩)]; exact classEquiv_243
                else
                  have h_243_244ge : 244 ≤ i.val := Nat.le_of_not_lt h_243_244
                  if h_244_245 : i.val < 245 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_244_245) h_243_244ge) : i = ⟨244, by decide⟩)]; exact classEquiv_244
                  else
                    have h_244_245ge : 245 ≤ i.val := Nat.le_of_not_lt h_244_245
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_243_246) h_244_245ge) : i = ⟨245, by decide⟩)]; exact classEquiv_245
              else
                have h_243_246ge : 246 ≤ i.val := Nat.le_of_not_lt h_243_246
                if h_246_247 : i.val < 247 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_246_247) h_243_246ge) : i = ⟨246, by decide⟩)]; exact classEquiv_246
                else
                  have h_246_247ge : 247 ≤ i.val := Nat.le_of_not_lt h_246_247
                  if h_247_248 : i.val < 248 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_247_248) h_246_247ge) : i = ⟨247, by decide⟩)]; exact classEquiv_247
                  else
                    have h_247_248ge : 248 ≤ i.val := Nat.le_of_not_lt h_247_248
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_243_249) h_247_248ge) : i = ⟨248, by decide⟩)]; exact classEquiv_248
            else
              have h_243_249ge : 249 ≤ i.val := Nat.le_of_not_lt h_243_249
              if h_249_252 : i.val < 252 then
                if h_249_250 : i.val < 250 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_249_250) h_243_249ge) : i = ⟨249, by decide⟩)]; exact classEquiv_249
                else
                  have h_249_250ge : 250 ≤ i.val := Nat.le_of_not_lt h_249_250
                  if h_250_251 : i.val < 251 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_250_251) h_249_250ge) : i = ⟨250, by decide⟩)]; exact classEquiv_250
                  else
                    have h_250_251ge : 251 ≤ i.val := Nat.le_of_not_lt h_250_251
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_249_252) h_250_251ge) : i = ⟨251, by decide⟩)]; exact classEquiv_251
              else
                have h_249_252ge : 252 ≤ i.val := Nat.le_of_not_lt h_249_252
                if h_252_254 : i.val < 254 then
                  if h_252_253 : i.val < 253 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_252_253) h_249_252ge) : i = ⟨252, by decide⟩)]; exact classEquiv_252
                  else
                    have h_252_253ge : 253 ≤ i.val := Nat.le_of_not_lt h_252_253
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_252_254) h_252_253ge) : i = ⟨253, by decide⟩)]; exact classEquiv_253
                else
                  have h_252_254ge : 254 ≤ i.val := Nat.le_of_not_lt h_252_254
                  if h_254_255 : i.val < 255 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_254_255) h_252_254ge) : i = ⟨254, by decide⟩)]; exact classEquiv_254
                  else
                    have h_254_255ge : 255 ≤ i.val := Nat.le_of_not_lt h_254_255
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_205_256) h_254_255ge) : i = ⟨255, by decide⟩)]; exact classEquiv_255
      else
        have h_205_256ge : 256 ≤ i.val := Nat.le_of_not_lt h_205_256
        if h_256_281 : i.val < 281 then
          if h_256_268 : i.val < 268 then
            if h_256_262 : i.val < 262 then
              if h_256_259 : i.val < 259 then
                if h_256_257 : i.val < 257 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_256_257) h_205_256ge) : i = ⟨256, by decide⟩)]; exact classEquiv_256
                else
                  have h_256_257ge : 257 ≤ i.val := Nat.le_of_not_lt h_256_257
                  if h_257_258 : i.val < 258 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_257_258) h_256_257ge) : i = ⟨257, by decide⟩)]; exact classEquiv_257
                  else
                    have h_257_258ge : 258 ≤ i.val := Nat.le_of_not_lt h_257_258
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_256_259) h_257_258ge) : i = ⟨258, by decide⟩)]; exact classEquiv_258
              else
                have h_256_259ge : 259 ≤ i.val := Nat.le_of_not_lt h_256_259
                if h_259_260 : i.val < 260 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_259_260) h_256_259ge) : i = ⟨259, by decide⟩)]; exact classEquiv_259
                else
                  have h_259_260ge : 260 ≤ i.val := Nat.le_of_not_lt h_259_260
                  if h_260_261 : i.val < 261 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_260_261) h_259_260ge) : i = ⟨260, by decide⟩)]; exact classEquiv_260
                  else
                    have h_260_261ge : 261 ≤ i.val := Nat.le_of_not_lt h_260_261
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_256_262) h_260_261ge) : i = ⟨261, by decide⟩)]; exact classEquiv_261
            else
              have h_256_262ge : 262 ≤ i.val := Nat.le_of_not_lt h_256_262
              if h_262_265 : i.val < 265 then
                if h_262_263 : i.val < 263 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_262_263) h_256_262ge) : i = ⟨262, by decide⟩)]; exact classEquiv_262
                else
                  have h_262_263ge : 263 ≤ i.val := Nat.le_of_not_lt h_262_263
                  if h_263_264 : i.val < 264 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_263_264) h_262_263ge) : i = ⟨263, by decide⟩)]; exact classEquiv_263
                  else
                    have h_263_264ge : 264 ≤ i.val := Nat.le_of_not_lt h_263_264
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_262_265) h_263_264ge) : i = ⟨264, by decide⟩)]; exact classEquiv_264
              else
                have h_262_265ge : 265 ≤ i.val := Nat.le_of_not_lt h_262_265
                if h_265_266 : i.val < 266 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_265_266) h_262_265ge) : i = ⟨265, by decide⟩)]; exact classEquiv_265
                else
                  have h_265_266ge : 266 ≤ i.val := Nat.le_of_not_lt h_265_266
                  if h_266_267 : i.val < 267 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_266_267) h_265_266ge) : i = ⟨266, by decide⟩)]; exact classEquiv_266
                  else
                    have h_266_267ge : 267 ≤ i.val := Nat.le_of_not_lt h_266_267
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_256_268) h_266_267ge) : i = ⟨267, by decide⟩)]; exact classEquiv_267
          else
            have h_256_268ge : 268 ≤ i.val := Nat.le_of_not_lt h_256_268
            if h_268_274 : i.val < 274 then
              if h_268_271 : i.val < 271 then
                if h_268_269 : i.val < 269 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_268_269) h_256_268ge) : i = ⟨268, by decide⟩)]; exact classEquiv_268
                else
                  have h_268_269ge : 269 ≤ i.val := Nat.le_of_not_lt h_268_269
                  if h_269_270 : i.val < 270 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_269_270) h_268_269ge) : i = ⟨269, by decide⟩)]; exact classEquiv_269
                  else
                    have h_269_270ge : 270 ≤ i.val := Nat.le_of_not_lt h_269_270
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_268_271) h_269_270ge) : i = ⟨270, by decide⟩)]; exact classEquiv_270
              else
                have h_268_271ge : 271 ≤ i.val := Nat.le_of_not_lt h_268_271
                if h_271_272 : i.val < 272 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_271_272) h_268_271ge) : i = ⟨271, by decide⟩)]; exact classEquiv_271
                else
                  have h_271_272ge : 272 ≤ i.val := Nat.le_of_not_lt h_271_272
                  if h_272_273 : i.val < 273 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_272_273) h_271_272ge) : i = ⟨272, by decide⟩)]; exact classEquiv_272
                  else
                    have h_272_273ge : 273 ≤ i.val := Nat.le_of_not_lt h_272_273
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_268_274) h_272_273ge) : i = ⟨273, by decide⟩)]; exact classEquiv_273
            else
              have h_268_274ge : 274 ≤ i.val := Nat.le_of_not_lt h_268_274
              if h_274_277 : i.val < 277 then
                if h_274_275 : i.val < 275 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_274_275) h_268_274ge) : i = ⟨274, by decide⟩)]; exact classEquiv_274
                else
                  have h_274_275ge : 275 ≤ i.val := Nat.le_of_not_lt h_274_275
                  if h_275_276 : i.val < 276 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_275_276) h_274_275ge) : i = ⟨275, by decide⟩)]; exact classEquiv_275
                  else
                    have h_275_276ge : 276 ≤ i.val := Nat.le_of_not_lt h_275_276
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_274_277) h_275_276ge) : i = ⟨276, by decide⟩)]; exact classEquiv_276
              else
                have h_274_277ge : 277 ≤ i.val := Nat.le_of_not_lt h_274_277
                if h_277_279 : i.val < 279 then
                  if h_277_278 : i.val < 278 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_277_278) h_274_277ge) : i = ⟨277, by decide⟩)]; exact classEquiv_277
                  else
                    have h_277_278ge : 278 ≤ i.val := Nat.le_of_not_lt h_277_278
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_277_279) h_277_278ge) : i = ⟨278, by decide⟩)]; exact classEquiv_278
                else
                  have h_277_279ge : 279 ≤ i.val := Nat.le_of_not_lt h_277_279
                  if h_279_280 : i.val < 280 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_279_280) h_277_279ge) : i = ⟨279, by decide⟩)]; exact classEquiv_279
                  else
                    have h_279_280ge : 280 ≤ i.val := Nat.le_of_not_lt h_279_280
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_256_281) h_279_280ge) : i = ⟨280, by decide⟩)]; exact classEquiv_280
        else
          have h_256_281ge : 281 ≤ i.val := Nat.le_of_not_lt h_256_281
          if h_281_294 : i.val < 294 then
            if h_281_287 : i.val < 287 then
              if h_281_284 : i.val < 284 then
                if h_281_282 : i.val < 282 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_281_282) h_256_281ge) : i = ⟨281, by decide⟩)]; exact classEquiv_281
                else
                  have h_281_282ge : 282 ≤ i.val := Nat.le_of_not_lt h_281_282
                  if h_282_283 : i.val < 283 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_282_283) h_281_282ge) : i = ⟨282, by decide⟩)]; exact classEquiv_282
                  else
                    have h_282_283ge : 283 ≤ i.val := Nat.le_of_not_lt h_282_283
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_281_284) h_282_283ge) : i = ⟨283, by decide⟩)]; exact classEquiv_283
              else
                have h_281_284ge : 284 ≤ i.val := Nat.le_of_not_lt h_281_284
                if h_284_285 : i.val < 285 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_284_285) h_281_284ge) : i = ⟨284, by decide⟩)]; exact classEquiv_284
                else
                  have h_284_285ge : 285 ≤ i.val := Nat.le_of_not_lt h_284_285
                  if h_285_286 : i.val < 286 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_285_286) h_284_285ge) : i = ⟨285, by decide⟩)]; exact classEquiv_285
                  else
                    have h_285_286ge : 286 ≤ i.val := Nat.le_of_not_lt h_285_286
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_281_287) h_285_286ge) : i = ⟨286, by decide⟩)]; exact classEquiv_286
            else
              have h_281_287ge : 287 ≤ i.val := Nat.le_of_not_lt h_281_287
              if h_287_290 : i.val < 290 then
                if h_287_288 : i.val < 288 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_287_288) h_281_287ge) : i = ⟨287, by decide⟩)]; exact classEquiv_287
                else
                  have h_287_288ge : 288 ≤ i.val := Nat.le_of_not_lt h_287_288
                  if h_288_289 : i.val < 289 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_288_289) h_287_288ge) : i = ⟨288, by decide⟩)]; exact classEquiv_288
                  else
                    have h_288_289ge : 289 ≤ i.val := Nat.le_of_not_lt h_288_289
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_287_290) h_288_289ge) : i = ⟨289, by decide⟩)]; exact classEquiv_289
              else
                have h_287_290ge : 290 ≤ i.val := Nat.le_of_not_lt h_287_290
                if h_290_292 : i.val < 292 then
                  if h_290_291 : i.val < 291 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_290_291) h_287_290ge) : i = ⟨290, by decide⟩)]; exact classEquiv_290
                  else
                    have h_290_291ge : 291 ≤ i.val := Nat.le_of_not_lt h_290_291
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_290_292) h_290_291ge) : i = ⟨291, by decide⟩)]; exact classEquiv_291
                else
                  have h_290_292ge : 292 ≤ i.val := Nat.le_of_not_lt h_290_292
                  if h_292_293 : i.val < 293 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_292_293) h_290_292ge) : i = ⟨292, by decide⟩)]; exact classEquiv_292
                  else
                    have h_292_293ge : 293 ≤ i.val := Nat.le_of_not_lt h_292_293
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_281_294) h_292_293ge) : i = ⟨293, by decide⟩)]; exact classEquiv_293
          else
            have h_281_294ge : 294 ≤ i.val := Nat.le_of_not_lt h_281_294
            if h_294_300 : i.val < 300 then
              if h_294_297 : i.val < 297 then
                if h_294_295 : i.val < 295 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_294_295) h_281_294ge) : i = ⟨294, by decide⟩)]; exact classEquiv_294
                else
                  have h_294_295ge : 295 ≤ i.val := Nat.le_of_not_lt h_294_295
                  if h_295_296 : i.val < 296 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_295_296) h_294_295ge) : i = ⟨295, by decide⟩)]; exact classEquiv_295
                  else
                    have h_295_296ge : 296 ≤ i.val := Nat.le_of_not_lt h_295_296
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_294_297) h_295_296ge) : i = ⟨296, by decide⟩)]; exact classEquiv_296
              else
                have h_294_297ge : 297 ≤ i.val := Nat.le_of_not_lt h_294_297
                if h_297_298 : i.val < 298 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_297_298) h_294_297ge) : i = ⟨297, by decide⟩)]; exact classEquiv_297
                else
                  have h_297_298ge : 298 ≤ i.val := Nat.le_of_not_lt h_297_298
                  if h_298_299 : i.val < 299 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_298_299) h_297_298ge) : i = ⟨298, by decide⟩)]; exact classEquiv_298
                  else
                    have h_298_299ge : 299 ≤ i.val := Nat.le_of_not_lt h_298_299
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_294_300) h_298_299ge) : i = ⟨299, by decide⟩)]; exact classEquiv_299
            else
              have h_294_300ge : 300 ≤ i.val := Nat.le_of_not_lt h_294_300
              if h_300_303 : i.val < 303 then
                if h_300_301 : i.val < 301 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_300_301) h_294_300ge) : i = ⟨300, by decide⟩)]; exact classEquiv_300
                else
                  have h_300_301ge : 301 ≤ i.val := Nat.le_of_not_lt h_300_301
                  if h_301_302 : i.val < 302 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_301_302) h_300_301ge) : i = ⟨301, by decide⟩)]; exact classEquiv_301
                  else
                    have h_301_302ge : 302 ≤ i.val := Nat.le_of_not_lt h_301_302
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_300_303) h_301_302ge) : i = ⟨302, by decide⟩)]; exact classEquiv_302
              else
                have h_300_303ge : 303 ≤ i.val := Nat.le_of_not_lt h_300_303
                if h_303_305 : i.val < 305 then
                  if h_303_304 : i.val < 304 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_303_304) h_300_303ge) : i = ⟨303, by decide⟩)]; exact classEquiv_303
                  else
                    have h_303_304ge : 304 ≤ i.val := Nat.le_of_not_lt h_303_304
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_303_305) h_303_304ge) : i = ⟨304, by decide⟩)]; exact classEquiv_304
                else
                  have h_303_305ge : 305 ≤ i.val := Nat.le_of_not_lt h_303_305
                  if h_305_306 : i.val < 306 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_305_306) h_303_305ge) : i = ⟨305, by decide⟩)]; exact classEquiv_305
                  else
                    have h_305_306ge : 306 ≤ i.val := Nat.le_of_not_lt h_305_306
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_205_307) h_305_306ge) : i = ⟨306, by decide⟩)]; exact classEquiv_306
    else
      have h_205_307ge : 307 ≤ i.val := Nat.le_of_not_lt h_205_307
      if h_307_358 : i.val < 358 then
        if h_307_332 : i.val < 332 then
          if h_307_319 : i.val < 319 then
            if h_307_313 : i.val < 313 then
              if h_307_310 : i.val < 310 then
                if h_307_308 : i.val < 308 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_307_308) h_205_307ge) : i = ⟨307, by decide⟩)]; exact classEquiv_307
                else
                  have h_307_308ge : 308 ≤ i.val := Nat.le_of_not_lt h_307_308
                  if h_308_309 : i.val < 309 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_308_309) h_307_308ge) : i = ⟨308, by decide⟩)]; exact classEquiv_308
                  else
                    have h_308_309ge : 309 ≤ i.val := Nat.le_of_not_lt h_308_309
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_307_310) h_308_309ge) : i = ⟨309, by decide⟩)]; exact classEquiv_309
              else
                have h_307_310ge : 310 ≤ i.val := Nat.le_of_not_lt h_307_310
                if h_310_311 : i.val < 311 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_310_311) h_307_310ge) : i = ⟨310, by decide⟩)]; exact classEquiv_310
                else
                  have h_310_311ge : 311 ≤ i.val := Nat.le_of_not_lt h_310_311
                  if h_311_312 : i.val < 312 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_311_312) h_310_311ge) : i = ⟨311, by decide⟩)]; exact classEquiv_311
                  else
                    have h_311_312ge : 312 ≤ i.val := Nat.le_of_not_lt h_311_312
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_307_313) h_311_312ge) : i = ⟨312, by decide⟩)]; exact classEquiv_312
            else
              have h_307_313ge : 313 ≤ i.val := Nat.le_of_not_lt h_307_313
              if h_313_316 : i.val < 316 then
                if h_313_314 : i.val < 314 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_313_314) h_307_313ge) : i = ⟨313, by decide⟩)]; exact classEquiv_313
                else
                  have h_313_314ge : 314 ≤ i.val := Nat.le_of_not_lt h_313_314
                  if h_314_315 : i.val < 315 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_314_315) h_313_314ge) : i = ⟨314, by decide⟩)]; exact classEquiv_314
                  else
                    have h_314_315ge : 315 ≤ i.val := Nat.le_of_not_lt h_314_315
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_313_316) h_314_315ge) : i = ⟨315, by decide⟩)]; exact classEquiv_315
              else
                have h_313_316ge : 316 ≤ i.val := Nat.le_of_not_lt h_313_316
                if h_316_317 : i.val < 317 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_316_317) h_313_316ge) : i = ⟨316, by decide⟩)]; exact classEquiv_316
                else
                  have h_316_317ge : 317 ≤ i.val := Nat.le_of_not_lt h_316_317
                  if h_317_318 : i.val < 318 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_317_318) h_316_317ge) : i = ⟨317, by decide⟩)]; exact classEquiv_317
                  else
                    have h_317_318ge : 318 ≤ i.val := Nat.le_of_not_lt h_317_318
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_307_319) h_317_318ge) : i = ⟨318, by decide⟩)]; exact classEquiv_318
          else
            have h_307_319ge : 319 ≤ i.val := Nat.le_of_not_lt h_307_319
            if h_319_325 : i.val < 325 then
              if h_319_322 : i.val < 322 then
                if h_319_320 : i.val < 320 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_319_320) h_307_319ge) : i = ⟨319, by decide⟩)]; exact classEquiv_319
                else
                  have h_319_320ge : 320 ≤ i.val := Nat.le_of_not_lt h_319_320
                  if h_320_321 : i.val < 321 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_320_321) h_319_320ge) : i = ⟨320, by decide⟩)]; exact classEquiv_320
                  else
                    have h_320_321ge : 321 ≤ i.val := Nat.le_of_not_lt h_320_321
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_319_322) h_320_321ge) : i = ⟨321, by decide⟩)]; exact classEquiv_321
              else
                have h_319_322ge : 322 ≤ i.val := Nat.le_of_not_lt h_319_322
                if h_322_323 : i.val < 323 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_322_323) h_319_322ge) : i = ⟨322, by decide⟩)]; exact classEquiv_322
                else
                  have h_322_323ge : 323 ≤ i.val := Nat.le_of_not_lt h_322_323
                  if h_323_324 : i.val < 324 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_323_324) h_322_323ge) : i = ⟨323, by decide⟩)]; exact classEquiv_323
                  else
                    have h_323_324ge : 324 ≤ i.val := Nat.le_of_not_lt h_323_324
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_319_325) h_323_324ge) : i = ⟨324, by decide⟩)]; exact classEquiv_324
            else
              have h_319_325ge : 325 ≤ i.val := Nat.le_of_not_lt h_319_325
              if h_325_328 : i.val < 328 then
                if h_325_326 : i.val < 326 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_325_326) h_319_325ge) : i = ⟨325, by decide⟩)]; exact classEquiv_325
                else
                  have h_325_326ge : 326 ≤ i.val := Nat.le_of_not_lt h_325_326
                  if h_326_327 : i.val < 327 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_326_327) h_325_326ge) : i = ⟨326, by decide⟩)]; exact classEquiv_326
                  else
                    have h_326_327ge : 327 ≤ i.val := Nat.le_of_not_lt h_326_327
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_325_328) h_326_327ge) : i = ⟨327, by decide⟩)]; exact classEquiv_327
              else
                have h_325_328ge : 328 ≤ i.val := Nat.le_of_not_lt h_325_328
                if h_328_330 : i.val < 330 then
                  if h_328_329 : i.val < 329 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_328_329) h_325_328ge) : i = ⟨328, by decide⟩)]; exact classEquiv_328
                  else
                    have h_328_329ge : 329 ≤ i.val := Nat.le_of_not_lt h_328_329
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_328_330) h_328_329ge) : i = ⟨329, by decide⟩)]; exact classEquiv_329
                else
                  have h_328_330ge : 330 ≤ i.val := Nat.le_of_not_lt h_328_330
                  if h_330_331 : i.val < 331 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_330_331) h_328_330ge) : i = ⟨330, by decide⟩)]; exact classEquiv_330
                  else
                    have h_330_331ge : 331 ≤ i.val := Nat.le_of_not_lt h_330_331
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_307_332) h_330_331ge) : i = ⟨331, by decide⟩)]; exact classEquiv_331
        else
          have h_307_332ge : 332 ≤ i.val := Nat.le_of_not_lt h_307_332
          if h_332_345 : i.val < 345 then
            if h_332_338 : i.val < 338 then
              if h_332_335 : i.val < 335 then
                if h_332_333 : i.val < 333 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_332_333) h_307_332ge) : i = ⟨332, by decide⟩)]; exact classEquiv_332
                else
                  have h_332_333ge : 333 ≤ i.val := Nat.le_of_not_lt h_332_333
                  if h_333_334 : i.val < 334 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_333_334) h_332_333ge) : i = ⟨333, by decide⟩)]; exact classEquiv_333
                  else
                    have h_333_334ge : 334 ≤ i.val := Nat.le_of_not_lt h_333_334
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_332_335) h_333_334ge) : i = ⟨334, by decide⟩)]; exact classEquiv_334
              else
                have h_332_335ge : 335 ≤ i.val := Nat.le_of_not_lt h_332_335
                if h_335_336 : i.val < 336 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_335_336) h_332_335ge) : i = ⟨335, by decide⟩)]; exact classEquiv_335
                else
                  have h_335_336ge : 336 ≤ i.val := Nat.le_of_not_lt h_335_336
                  if h_336_337 : i.val < 337 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_336_337) h_335_336ge) : i = ⟨336, by decide⟩)]; exact classEquiv_336
                  else
                    have h_336_337ge : 337 ≤ i.val := Nat.le_of_not_lt h_336_337
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_332_338) h_336_337ge) : i = ⟨337, by decide⟩)]; exact classEquiv_337
            else
              have h_332_338ge : 338 ≤ i.val := Nat.le_of_not_lt h_332_338
              if h_338_341 : i.val < 341 then
                if h_338_339 : i.val < 339 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_338_339) h_332_338ge) : i = ⟨338, by decide⟩)]; exact classEquiv_338
                else
                  have h_338_339ge : 339 ≤ i.val := Nat.le_of_not_lt h_338_339
                  if h_339_340 : i.val < 340 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_339_340) h_338_339ge) : i = ⟨339, by decide⟩)]; exact classEquiv_339
                  else
                    have h_339_340ge : 340 ≤ i.val := Nat.le_of_not_lt h_339_340
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_338_341) h_339_340ge) : i = ⟨340, by decide⟩)]; exact classEquiv_340
              else
                have h_338_341ge : 341 ≤ i.val := Nat.le_of_not_lt h_338_341
                if h_341_343 : i.val < 343 then
                  if h_341_342 : i.val < 342 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_341_342) h_338_341ge) : i = ⟨341, by decide⟩)]; exact classEquiv_341
                  else
                    have h_341_342ge : 342 ≤ i.val := Nat.le_of_not_lt h_341_342
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_341_343) h_341_342ge) : i = ⟨342, by decide⟩)]; exact classEquiv_342
                else
                  have h_341_343ge : 343 ≤ i.val := Nat.le_of_not_lt h_341_343
                  if h_343_344 : i.val < 344 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_343_344) h_341_343ge) : i = ⟨343, by decide⟩)]; exact classEquiv_343
                  else
                    have h_343_344ge : 344 ≤ i.val := Nat.le_of_not_lt h_343_344
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_332_345) h_343_344ge) : i = ⟨344, by decide⟩)]; exact classEquiv_344
          else
            have h_332_345ge : 345 ≤ i.val := Nat.le_of_not_lt h_332_345
            if h_345_351 : i.val < 351 then
              if h_345_348 : i.val < 348 then
                if h_345_346 : i.val < 346 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_345_346) h_332_345ge) : i = ⟨345, by decide⟩)]; exact classEquiv_345
                else
                  have h_345_346ge : 346 ≤ i.val := Nat.le_of_not_lt h_345_346
                  if h_346_347 : i.val < 347 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_346_347) h_345_346ge) : i = ⟨346, by decide⟩)]; exact classEquiv_346
                  else
                    have h_346_347ge : 347 ≤ i.val := Nat.le_of_not_lt h_346_347
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_345_348) h_346_347ge) : i = ⟨347, by decide⟩)]; exact classEquiv_347
              else
                have h_345_348ge : 348 ≤ i.val := Nat.le_of_not_lt h_345_348
                if h_348_349 : i.val < 349 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_348_349) h_345_348ge) : i = ⟨348, by decide⟩)]; exact classEquiv_348
                else
                  have h_348_349ge : 349 ≤ i.val := Nat.le_of_not_lt h_348_349
                  if h_349_350 : i.val < 350 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_349_350) h_348_349ge) : i = ⟨349, by decide⟩)]; exact classEquiv_349
                  else
                    have h_349_350ge : 350 ≤ i.val := Nat.le_of_not_lt h_349_350
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_345_351) h_349_350ge) : i = ⟨350, by decide⟩)]; exact classEquiv_350
            else
              have h_345_351ge : 351 ≤ i.val := Nat.le_of_not_lt h_345_351
              if h_351_354 : i.val < 354 then
                if h_351_352 : i.val < 352 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_351_352) h_345_351ge) : i = ⟨351, by decide⟩)]; exact classEquiv_351
                else
                  have h_351_352ge : 352 ≤ i.val := Nat.le_of_not_lt h_351_352
                  if h_352_353 : i.val < 353 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_352_353) h_351_352ge) : i = ⟨352, by decide⟩)]; exact classEquiv_352
                  else
                    have h_352_353ge : 353 ≤ i.val := Nat.le_of_not_lt h_352_353
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_351_354) h_352_353ge) : i = ⟨353, by decide⟩)]; exact classEquiv_353
              else
                have h_351_354ge : 354 ≤ i.val := Nat.le_of_not_lt h_351_354
                if h_354_356 : i.val < 356 then
                  if h_354_355 : i.val < 355 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_354_355) h_351_354ge) : i = ⟨354, by decide⟩)]; exact classEquiv_354
                  else
                    have h_354_355ge : 355 ≤ i.val := Nat.le_of_not_lt h_354_355
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_354_356) h_354_355ge) : i = ⟨355, by decide⟩)]; exact classEquiv_355
                else
                  have h_354_356ge : 356 ≤ i.val := Nat.le_of_not_lt h_354_356
                  if h_356_357 : i.val < 357 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_356_357) h_354_356ge) : i = ⟨356, by decide⟩)]; exact classEquiv_356
                  else
                    have h_356_357ge : 357 ≤ i.val := Nat.le_of_not_lt h_356_357
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_307_358) h_356_357ge) : i = ⟨357, by decide⟩)]; exact classEquiv_357
      else
        have h_307_358ge : 358 ≤ i.val := Nat.le_of_not_lt h_307_358
        if h_358_384 : i.val < 384 then
          if h_358_371 : i.val < 371 then
            if h_358_364 : i.val < 364 then
              if h_358_361 : i.val < 361 then
                if h_358_359 : i.val < 359 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_358_359) h_307_358ge) : i = ⟨358, by decide⟩)]; exact classEquiv_358
                else
                  have h_358_359ge : 359 ≤ i.val := Nat.le_of_not_lt h_358_359
                  if h_359_360 : i.val < 360 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_359_360) h_358_359ge) : i = ⟨359, by decide⟩)]; exact classEquiv_359
                  else
                    have h_359_360ge : 360 ≤ i.val := Nat.le_of_not_lt h_359_360
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_358_361) h_359_360ge) : i = ⟨360, by decide⟩)]; exact classEquiv_360
              else
                have h_358_361ge : 361 ≤ i.val := Nat.le_of_not_lt h_358_361
                if h_361_362 : i.val < 362 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_361_362) h_358_361ge) : i = ⟨361, by decide⟩)]; exact classEquiv_361
                else
                  have h_361_362ge : 362 ≤ i.val := Nat.le_of_not_lt h_361_362
                  if h_362_363 : i.val < 363 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_362_363) h_361_362ge) : i = ⟨362, by decide⟩)]; exact classEquiv_362
                  else
                    have h_362_363ge : 363 ≤ i.val := Nat.le_of_not_lt h_362_363
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_358_364) h_362_363ge) : i = ⟨363, by decide⟩)]; exact classEquiv_363
            else
              have h_358_364ge : 364 ≤ i.val := Nat.le_of_not_lt h_358_364
              if h_364_367 : i.val < 367 then
                if h_364_365 : i.val < 365 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_364_365) h_358_364ge) : i = ⟨364, by decide⟩)]; exact classEquiv_364
                else
                  have h_364_365ge : 365 ≤ i.val := Nat.le_of_not_lt h_364_365
                  if h_365_366 : i.val < 366 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_365_366) h_364_365ge) : i = ⟨365, by decide⟩)]; exact classEquiv_365
                  else
                    have h_365_366ge : 366 ≤ i.val := Nat.le_of_not_lt h_365_366
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_364_367) h_365_366ge) : i = ⟨366, by decide⟩)]; exact classEquiv_366
              else
                have h_364_367ge : 367 ≤ i.val := Nat.le_of_not_lt h_364_367
                if h_367_369 : i.val < 369 then
                  if h_367_368 : i.val < 368 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_367_368) h_364_367ge) : i = ⟨367, by decide⟩)]; exact classEquiv_367
                  else
                    have h_367_368ge : 368 ≤ i.val := Nat.le_of_not_lt h_367_368
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_367_369) h_367_368ge) : i = ⟨368, by decide⟩)]; exact classEquiv_368
                else
                  have h_367_369ge : 369 ≤ i.val := Nat.le_of_not_lt h_367_369
                  if h_369_370 : i.val < 370 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_369_370) h_367_369ge) : i = ⟨369, by decide⟩)]; exact classEquiv_369
                  else
                    have h_369_370ge : 370 ≤ i.val := Nat.le_of_not_lt h_369_370
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_358_371) h_369_370ge) : i = ⟨370, by decide⟩)]; exact classEquiv_370
          else
            have h_358_371ge : 371 ≤ i.val := Nat.le_of_not_lt h_358_371
            if h_371_377 : i.val < 377 then
              if h_371_374 : i.val < 374 then
                if h_371_372 : i.val < 372 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_371_372) h_358_371ge) : i = ⟨371, by decide⟩)]; exact classEquiv_371
                else
                  have h_371_372ge : 372 ≤ i.val := Nat.le_of_not_lt h_371_372
                  if h_372_373 : i.val < 373 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_372_373) h_371_372ge) : i = ⟨372, by decide⟩)]; exact classEquiv_372
                  else
                    have h_372_373ge : 373 ≤ i.val := Nat.le_of_not_lt h_372_373
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_371_374) h_372_373ge) : i = ⟨373, by decide⟩)]; exact classEquiv_373
              else
                have h_371_374ge : 374 ≤ i.val := Nat.le_of_not_lt h_371_374
                if h_374_375 : i.val < 375 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_374_375) h_371_374ge) : i = ⟨374, by decide⟩)]; exact classEquiv_374
                else
                  have h_374_375ge : 375 ≤ i.val := Nat.le_of_not_lt h_374_375
                  if h_375_376 : i.val < 376 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_375_376) h_374_375ge) : i = ⟨375, by decide⟩)]; exact classEquiv_375
                  else
                    have h_375_376ge : 376 ≤ i.val := Nat.le_of_not_lt h_375_376
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_371_377) h_375_376ge) : i = ⟨376, by decide⟩)]; exact classEquiv_376
            else
              have h_371_377ge : 377 ≤ i.val := Nat.le_of_not_lt h_371_377
              if h_377_380 : i.val < 380 then
                if h_377_378 : i.val < 378 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_377_378) h_371_377ge) : i = ⟨377, by decide⟩)]; exact classEquiv_377
                else
                  have h_377_378ge : 378 ≤ i.val := Nat.le_of_not_lt h_377_378
                  if h_378_379 : i.val < 379 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_378_379) h_377_378ge) : i = ⟨378, by decide⟩)]; exact classEquiv_378
                  else
                    have h_378_379ge : 379 ≤ i.val := Nat.le_of_not_lt h_378_379
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_377_380) h_378_379ge) : i = ⟨379, by decide⟩)]; exact classEquiv_379
              else
                have h_377_380ge : 380 ≤ i.val := Nat.le_of_not_lt h_377_380
                if h_380_382 : i.val < 382 then
                  if h_380_381 : i.val < 381 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_380_381) h_377_380ge) : i = ⟨380, by decide⟩)]; exact classEquiv_380
                  else
                    have h_380_381ge : 381 ≤ i.val := Nat.le_of_not_lt h_380_381
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_380_382) h_380_381ge) : i = ⟨381, by decide⟩)]; exact classEquiv_381
                else
                  have h_380_382ge : 382 ≤ i.val := Nat.le_of_not_lt h_380_382
                  if h_382_383 : i.val < 383 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_382_383) h_380_382ge) : i = ⟨382, by decide⟩)]; exact classEquiv_382
                  else
                    have h_382_383ge : 383 ≤ i.val := Nat.le_of_not_lt h_382_383
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_358_384) h_382_383ge) : i = ⟨383, by decide⟩)]; exact classEquiv_383
        else
          have h_358_384ge : 384 ≤ i.val := Nat.le_of_not_lt h_358_384
          if h_384_397 : i.val < 397 then
            if h_384_390 : i.val < 390 then
              if h_384_387 : i.val < 387 then
                if h_384_385 : i.val < 385 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_384_385) h_358_384ge) : i = ⟨384, by decide⟩)]; exact classEquiv_384
                else
                  have h_384_385ge : 385 ≤ i.val := Nat.le_of_not_lt h_384_385
                  if h_385_386 : i.val < 386 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_385_386) h_384_385ge) : i = ⟨385, by decide⟩)]; exact classEquiv_385
                  else
                    have h_385_386ge : 386 ≤ i.val := Nat.le_of_not_lt h_385_386
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_384_387) h_385_386ge) : i = ⟨386, by decide⟩)]; exact classEquiv_386
              else
                have h_384_387ge : 387 ≤ i.val := Nat.le_of_not_lt h_384_387
                if h_387_388 : i.val < 388 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_387_388) h_384_387ge) : i = ⟨387, by decide⟩)]; exact classEquiv_387
                else
                  have h_387_388ge : 388 ≤ i.val := Nat.le_of_not_lt h_387_388
                  if h_388_389 : i.val < 389 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_388_389) h_387_388ge) : i = ⟨388, by decide⟩)]; exact classEquiv_388
                  else
                    have h_388_389ge : 389 ≤ i.val := Nat.le_of_not_lt h_388_389
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_384_390) h_388_389ge) : i = ⟨389, by decide⟩)]; exact classEquiv_389
            else
              have h_384_390ge : 390 ≤ i.val := Nat.le_of_not_lt h_384_390
              if h_390_393 : i.val < 393 then
                if h_390_391 : i.val < 391 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_390_391) h_384_390ge) : i = ⟨390, by decide⟩)]; exact classEquiv_390
                else
                  have h_390_391ge : 391 ≤ i.val := Nat.le_of_not_lt h_390_391
                  if h_391_392 : i.val < 392 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_391_392) h_390_391ge) : i = ⟨391, by decide⟩)]; exact classEquiv_391
                  else
                    have h_391_392ge : 392 ≤ i.val := Nat.le_of_not_lt h_391_392
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_390_393) h_391_392ge) : i = ⟨392, by decide⟩)]; exact classEquiv_392
              else
                have h_390_393ge : 393 ≤ i.val := Nat.le_of_not_lt h_390_393
                if h_393_395 : i.val < 395 then
                  if h_393_394 : i.val < 394 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_393_394) h_390_393ge) : i = ⟨393, by decide⟩)]; exact classEquiv_393
                  else
                    have h_393_394ge : 394 ≤ i.val := Nat.le_of_not_lt h_393_394
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_393_395) h_393_394ge) : i = ⟨394, by decide⟩)]; exact classEquiv_394
                else
                  have h_393_395ge : 395 ≤ i.val := Nat.le_of_not_lt h_393_395
                  if h_395_396 : i.val < 396 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_395_396) h_393_395ge) : i = ⟨395, by decide⟩)]; exact classEquiv_395
                  else
                    have h_395_396ge : 396 ≤ i.val := Nat.le_of_not_lt h_395_396
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_384_397) h_395_396ge) : i = ⟨396, by decide⟩)]; exact classEquiv_396
          else
            have h_384_397ge : 397 ≤ i.val := Nat.le_of_not_lt h_384_397
            if h_397_403 : i.val < 403 then
              if h_397_400 : i.val < 400 then
                if h_397_398 : i.val < 398 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_397_398) h_384_397ge) : i = ⟨397, by decide⟩)]; exact classEquiv_397
                else
                  have h_397_398ge : 398 ≤ i.val := Nat.le_of_not_lt h_397_398
                  if h_398_399 : i.val < 399 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_398_399) h_397_398ge) : i = ⟨398, by decide⟩)]; exact classEquiv_398
                  else
                    have h_398_399ge : 399 ≤ i.val := Nat.le_of_not_lt h_398_399
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_397_400) h_398_399ge) : i = ⟨399, by decide⟩)]; exact classEquiv_399
              else
                have h_397_400ge : 400 ≤ i.val := Nat.le_of_not_lt h_397_400
                if h_400_401 : i.val < 401 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_400_401) h_397_400ge) : i = ⟨400, by decide⟩)]; exact classEquiv_400
                else
                  have h_400_401ge : 401 ≤ i.val := Nat.le_of_not_lt h_400_401
                  if h_401_402 : i.val < 402 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_401_402) h_400_401ge) : i = ⟨401, by decide⟩)]; exact classEquiv_401
                  else
                    have h_401_402ge : 402 ≤ i.val := Nat.le_of_not_lt h_401_402
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_397_403) h_401_402ge) : i = ⟨402, by decide⟩)]; exact classEquiv_402
            else
              have h_397_403ge : 403 ≤ i.val := Nat.le_of_not_lt h_397_403
              if h_403_406 : i.val < 406 then
                if h_403_404 : i.val < 404 then
                  rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_403_404) h_397_403ge) : i = ⟨403, by decide⟩)]; exact classEquiv_403
                else
                  have h_403_404ge : 404 ≤ i.val := Nat.le_of_not_lt h_403_404
                  if h_404_405 : i.val < 405 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_404_405) h_403_404ge) : i = ⟨404, by decide⟩)]; exact classEquiv_404
                  else
                    have h_404_405ge : 405 ≤ i.val := Nat.le_of_not_lt h_404_405
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_403_406) h_404_405ge) : i = ⟨405, by decide⟩)]; exact classEquiv_405
              else
                have h_403_406ge : 406 ≤ i.val := Nat.le_of_not_lt h_403_406
                if h_406_408 : i.val < 408 then
                  if h_406_407 : i.val < 407 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_406_407) h_403_406ge) : i = ⟨406, by decide⟩)]; exact classEquiv_406
                  else
                    have h_406_407ge : 407 ≤ i.val := Nat.le_of_not_lt h_406_407
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_406_408) h_406_407ge) : i = ⟨407, by decide⟩)]; exact classEquiv_407
                else
                  have h_406_408ge : 408 ≤ i.val := Nat.le_of_not_lt h_406_408
                  if h_408_409 : i.val < 409 then
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ h_408_409) h_406_408ge) : i = ⟨408, by decide⟩)]; exact classEquiv_408
                  else
                    have h_408_409ge : 409 ≤ i.val := Nat.le_of_not_lt h_408_409
                    rw [(Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hhi0) h_408_409ge) : i = ⟨409, by decide⟩)]; exact classEquiv_409

end

end SelfDistributive.ClassEquiv
