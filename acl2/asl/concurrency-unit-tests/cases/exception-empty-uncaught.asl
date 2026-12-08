type Empty of exception {-};

func main() => integer
begin
    throw Empty {-};
end;
