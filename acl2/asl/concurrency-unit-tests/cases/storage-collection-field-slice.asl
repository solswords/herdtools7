var bank: collection {word: bits(4), flag: bits(1)};

func main() => integer
begin
    bank.word = '1001';
    let offset = 1;
    bank.word[offset+:2] = '11';
    return if bank.word == '1111' then 1 else 0;
end;
