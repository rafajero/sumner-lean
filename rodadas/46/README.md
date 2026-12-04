# Rodada 46 · Duas estrelas de três folhas em nove vértices

Para quaisquer dois sentidos prescritos, todo torneio com pelo menos nove vértices contém duas estrelas disjuntas de quatro vértices. Cada estrela tem três folhas, e as setas entram todas no centro ou saem todas dele. O resultado é válido para os quatro pares de sentidos. O enunciado formal entrega uma imersão injetiva com rótulos. [Teorema](Sumner_LabelledStars.lean) · [Lema de escolha](Sumner_StarPairs.lean)

Basta considerar nove vértices e inverter as setas se necessário para escolher a primeira estrela de saída. Se cinco vértices não comportam a segunda estrela, todos têm exatamente dois sucessores e dois predecessores no conjunto. Assim, a mesma escolha da primeira estrela pode servir para qualquer sentido da segunda.

Se um centro tem cinco sucessores, fixe cinco deles em um conjunto A. Sobram três outros vértices B. Podemos deixar como resto B e qualquer par de A. Se todos esses restos fossem regulares, para cada a em A o número de sucessores de a em B mais a sua vitória contra o outro vértice do par seria sempre dois. Mas algum a em A ganha de um vértice de A e perde para outro.

Se todos os graus de saída são no máximo quatro, a soma dos graus obriga cada grau a ser quatro. Fixe um centro x e tome os quatro sucessores A e os quatro predecessores B. Para cada a em A, podemos deixar B e a como resto. Regularidade de todos os restos implicaria que todo a tem dois sucessores em B, logo dois em A, pois x vence a. Isso daria oito vitórias internas em um torneio de quatro vértices, onde existem seis.

A cota uniforme nove é ótima. Chen, Lu e West exibem um torneio de ordem oito sem duas estrelas de saída disjuntas. Mat prova o análogo em três vezes o número de folhas quando há ao menos quatro folhas por estrela. Consultamos também a contagem de graus do projeto e os lemas de conjuntos finitos da Mathlib; a prioridade bibliográfica do caso de nove permanece indeterminada. [Chen, Lu e West, teorema 3](https://dwest.web.illinois.edu/pubs/stars.pdf) · [Mat, teorema 3](https://doi.org/10.5281/zenodo.24663659)

Na pasta `rodadas/09`, execute `lake env python3 ../34/verify.py ../46`. A investigação seguinte aplica a reserva de nove vértices à família de estrelas ligadas a um sumidouro comum.

O Lean 4.8.0 compilou os arquivos. A auditoria de 4 declarações encontrou apenas os axiomas padrão e o núcleo revalidou 1.464 declarações da cadeia de dependências. [Log](verification.log)

Registro no Left to Solve como [nota pública 1244459](https://lefttosolve.com/api/desk/board?problem=SumnerUniversalTournamentConjecture.sumner_conjecture&since=1244458).
