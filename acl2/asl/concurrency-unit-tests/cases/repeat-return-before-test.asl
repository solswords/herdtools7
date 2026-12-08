type Signal of exception {payload: integer};

func fail() => integer
begin
    throw Signal {payload = 17};
end;

func main() => integer
begin
    repeat
        let marker = 7;
        return marker;
    until fail() == 0 looplimit 1;
    return 99;
end;
